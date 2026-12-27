"""The balanced Poisson masses, the field d_n and the stationary terms on the board of side n.

Notation of Sections 3.2 and 3.3 of the paper. The unknowns are the potentials z of the 6n - 2 lines, ordered as
rows, columns, differences i - j and sums i + j. The masses are x_e = P_e. Floating-point arithmetic, no error bounds.
No value of Q(n) is used."""
import numpy as np

FAMILIES = "RCDA"


class Board:
    def __init__(self, n):
        self.n = n
        i, j = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
        self.lines = np.stack([i, n + j, 2*n + (i - j + n - 1), 4*n - 1 + i + j])
        self.size = 6*n - 2
        self.start = {"R": 0, "C": n, "D": 2*n, "A": 4*n - 1}
        self.length = {"R": n, "C": n, "D": 2*n - 1, "A": 2*n - 1}
        self.index = {"R": i.ravel(), "C": j.ravel(), "D": (i - j + n - 1).ravel(), "A": (i + j).ravel()}
        self.oblique = np.zeros(self.size)
        self.oblique[2*n:] = 1
        w = np.zeros(self.size)
        w[:n], w[n:2*n] = 1, -1
        self.E = np.outer(w, w)/(2*n)
        self._solve()

    def read(self, z):
        """Sum of the potentials of the four lines of each cell."""
        return z[self.lines].sum(axis=0)

    def margins(self, x):
        """Sum of a table over each line."""
        return np.bincount(self.lines.ravel(), np.broadcast_to(x, self.lines.shape).ravel(), self.size)

    def gram(self, x, u):
        """diag(0, 0, u_D, u_A) + sum_e x_e v_e v_e^T."""
        G = np.zeros((self.size, self.size))
        for a in range(4):
            for b in range(4):
                np.add.at(G, (self.lines[a].ravel(), self.lines[b].ravel()), x.ravel())
        G[np.diag_indices(self.size)] += u*self.oblique
        return G

    def _solve(self):
        """Newton's method for the balanced Poisson masses (t = 0)."""
        n = self.n
        z = np.zeros(self.size)
        z[:2*n] = -0.5*np.log(n) + 0.25
        z[2*n:] = -0.5
        for _ in range(60):
            x, u = np.exp(self.read(z)), np.exp(z)*self.oblique
            f = self.margins(x) + u - 1
            step = np.linalg.solve(self.gram(x, u) + self.E, f + self.E @ z)
            z = z - step*min(1, 1/max(1e-300, np.abs(step).max()))
            if np.abs(step).max() < 1e-14:
                break
        self.z, self.x, self.u = z, np.exp(self.read(z)), np.exp(z)*self.oblique
        self.G = self.gram(self.x, self.u)
        self.field = np.eye(self.size) + self.E - np.linalg.inv(self.G + self.E)

    def block(self, F, H):
        """Block of the field d_n between two families of lines."""
        a, b = self.start[F], self.start[H]
        return self.field[a:a + self.length[F], b:b + self.length[H]]

    def stationary(self, count=3):
        """d_0(n), ..., d_{count-1}(n) of the paper, by truncated series in t."""
        n, T = self.n, count + 3
        h = 1/n

        def mul(a, b):
            c = np.zeros_like(a)
            for i in range(T):
                for k in range(T - i):
                    c[i + k] += a[i]*b[k]
            return c

        def exp(a):
            c = np.zeros_like(a)
            c[0] = np.exp(a[0])
            for m in range(1, T):
                c[m] = sum(k*a[k]*c[m - k] for k in range(1, m + 1))/m
            return c

        def log(a):
            c = np.zeros_like(a)
            c[0] = np.log(a[0])
            for m in range(1, T):
                c[m] = (a[m] - sum(k*c[k]*a[m - k] for k in range(1, m))/m)/a[0]
            return c

        def shift(a):
            c = np.zeros_like(a)
            c[1:] = a[:T - 1]
            return c

        one = np.zeros((T, n, n))
        one[0] = 1
        z = np.zeros((T, self.size))
        z[0] = self.z
        P = np.zeros((T, n, n))
        P[0] = n*self.x
        for m in range(1, T):                       # log P = read(z) + log n - 3 log(1 - tP), order by order
            r = np.stack([self.read(z[k]) for k in range(T)])
            r[0] += np.log(n)
            Pm = exp(r - 3*log(one - shift(P)))
            z[m] = -np.linalg.solve(self.G + self.E, self.margins(Pm[m])*h + (exp(z)*self.oblique)[m])
            r[m] = self.read(z[m])
            P = exp(r - 3*log(one - shift(P)))
            P[m + 1:] = 0
        U = exp(z)*self.oblique
        q, v = one - shift(P), one - 4*shift(P)
        lq, lv, lP = log(q), log(v), log(P)
        g = mul(mul(P, q), exp(-lv))
        S = np.stack([self.gram(g[k]*h, U[k]) for k in range(T)])
        S[0] += self.E
        D = np.stack([np.diag(S[k]) - (np.diag(self.E) if k == 0 else 0) for k in range(T)])
        lD = log(D)
        product = mul(q, lq)
        quotient = np.zeros_like(product)
        quotient[:T - 1] = product[1:]
        ulogu = np.zeros((T, self.size))
        ob = self.oblique > 0
        ulogu[:, ob] = mul(U[:, ob], z[:, ob])
        J = (-mul(P, lP) + 3*quotient).sum((1, 2))*h*h - ulogu.sum(1)*h - 0.5*h*lD.sum(1)
        l = -0.5*h*h*(lv - 4*lq).sum((1, 2))
        inv = np.linalg.inv(S[0])
        K = [inv @ S[k] for k in range(1, count + 1)]
        tr = np.zeros(count + 1)
        power = {(1, k): K[k - 1] for k in range(1, count + 1)}
        for a in range(1, count + 1):
            for m in range(a, count + 1):
                tr[m] += (-1)**(a + 1)/a*np.trace(power[(a, m)])
            for m in range(a + 1, count + 1):
                power[(a + 1, m)] = sum(power[(a, c)] @ K[m - c - 1] for c in range(a, m))
        b = 0.5*(tr - lD.sum(1)[:count + 1])
        return [-J[j + 1] - l[j + 2] + b[j] for j in range(1, count + 1)]
