"""Numerical values of d_0(n), d_1(n), d_2(n) of Section 3.2, by a method independent of board.py.

The stationary point z(t) is solved for complex t on a circle, the regularized difference W_n(t) between the two
stationary points is evaluated there, and d_j(n) is read as the coefficient of t^(j+1) by the discrete form of
Cauchy's formula. No response formula is used. These are estimates without error bounds.

Usage: python3 d2_cauchy.py n1 n2 ...    (radius 0.03 and 32 points; the radius 0.02 is used as a check)

The file d2_values.txt contains the output for n = 24, 36, ..., 120."""
import sys
import numpy as np


def board(n):
    m = 6*n - 2
    lines = np.array([[i, n + j, 2*n + (i - j + n - 1), 2*n + (2*n - 1) + (i + j)] for i in range(n) for j in range(n)])
    oblique = np.zeros(m, bool); oblique[2*n:] = True
    om = np.zeros(m); om[:n] = 1; om[n:2*n] = -1
    E = np.outer(om, om)/(2*n)
    I = np.concatenate([lines[:, a] for a in range(4) for _ in range(4)])
    J = np.concatenate([lines[:, b] for _ in range(4) for b in range(4)])
    flat = I*m + J

    def T(z): return z[lines].sum(axis=1)

    def R(v):
        w = np.repeat(v, 4)/n; k = lines.ravel()
        if np.iscomplexobj(w):
            return np.bincount(k, w.real, m) + 1j*np.bincount(k, w.imag, m)
        return np.bincount(k, w, m)

    def S(g, u):
        w = np.tile(g/n, 16)
        if np.iscomplexobj(w):
            M = (np.bincount(flat, w.real, m*m) + 1j*np.bincount(flat, w.imag, m*m)).reshape(m, m)
        else:
            M = np.bincount(flat, w, m*m).reshape(m, m)
        M[np.diag_indices(m)] += np.where(oblique, u, 0)
        return M

    def root(v, t):
        p = v.copy()
        for _ in range(60):
            dp = (p*(1 - t*p)**3 - v)/((1 - t*p)**2*(1 - 4*t*p)); p = p - dp
            if np.max(np.abs(dp)) <= 1e-17*np.max(np.abs(p)): break
        return p

    def residual(z, t):
        p = root(np.exp(T(z)), t); u = np.where(oblique, np.exp(z), 0)
        return R(p) + u - 1, p, u

    def solve(t, z0):
        z = z0.astype(complex if t != 0 else float); F, p, u = residual(z, t)
        for _ in range(100):
            dz = np.linalg.solve(S(p*(1 - t*p)/(1 - 4*t*p), u) + E, F); lam = 1.0
            while True:
                Fn, pn, un = residual(z - lam*dz, t)
                if np.max(np.abs(Fn)) < np.max(np.abs(F)) or lam < 1e-6 or np.max(np.abs(F)) < 1e-15: break
                lam /= 2
            z, F, p, u = z - lam*dz, Fn, pn, un
            if np.max(np.abs(lam*dz)) < 1e-15 and np.max(np.abs(F)) < 1e-14: break
        return z, p, u, np.max(np.abs(F))

    def pieces(t, z, p, u):
        M = S(p*(1 - t*p)/(1 - 4*t*p), u); D = np.diag(M).copy()
        if t == 0:
            loc, l = -p*np.log(p) - 3*p, 0.0
        else:
            loc = -p*np.log(p) + (3/t)*(1 - t*p)*np.log(1 - t*p)
            l = -0.5*np.mean(np.log(1 - 4*t*p) - 4*np.log(1 - t*p))
        h = np.mean(loc) - np.sum(u*np.where(oblique, z, 0))/n
        return M, D, h - 0.5*np.sum(np.log(D))/n, l

    z0, p0, u0, r0 = solve(0.0, np.zeros(m))
    S0, D0, J0, _ = pieces(0.0, z0, p0, u0); M2 = np.mean(p0**2); base = (S0 + E)/D0[:, None]

    def W(t):
        z, p, u, res = solve(t, z0); M, D, J, l = pieces(t, z, p, u)
        sg, ld = np.linalg.slogdet(np.linalg.solve(base, (M + E)/D[:, None]))
        return (J0 - J)/t - l/t**2 + 0.5*(np.log(sg) + ld) - 1.5*M2, res
    return W, r0


def coefficients(n, r, N):
    W, r0 = board(n); worst = r0; c = np.zeros(4, complex)
    for k in range(N//2 + 1):                     # W(conj t) = conj W(t)
        t = r*np.exp(2j*np.pi*k/N)
        if k in (0, N//2): t = complex(t.real, 0)
        w, res = W(t); worst = max(worst, res); q = 1 if k in (0, N//2) else 2
        for j in range(4): c[j] += q*(w*t**(-j)).real/N
    return c.real, worst


if __name__ == '__main__':
    print('   n     r   W[0]        d0(n)               d1(n)               d2(n)               residual')
    for n in map(int, sys.argv[1:]):
        for r in (0.03, 0.02):
            c, worst = coefficients(n, r, 32)
            print(f'{n:4d}  {r:.2f}  {c[0]:+.1e}  {c[1]:+.13f}  {c[2]:+.13f}  {c[3]:+.11f}  {worst:.0e}', flush=True)
