"""Exact check that the cells of every row of the certificate cover its domain.

Usage: python3 coverage.py tree.txt

Every polytope of tree.txt is rebuilt from its integer planes.  Its vertices are computed with Cramer's rule for all the
subsets of planes, without using those of the certificate, and it is triangulated in integers.  This gives its volume and
its first and second moments as fractions.  For each row the program verifies that
 (1) the two parts of every division have together the volume of the divided polytope, and the volumes of all the cells
     add up to one, which is the volume of the unit cube, with the correct moments of degree one and two;
 (2) the volume and the moments of degree one and two of the cells inside the domain are those of the domain given in
     the paper;
 (3) the computed volume, centroid and covariance of every polytope agree with the exact ones within the declared
     errors, 1e-14 relative for the volume and 1e-13 for the other entries.
The program stops with an error if (1) fails, and reports (2) and (3) for each row."""
import sys
import time
import itertools
from fractions import Fraction as Fr
from math import factorial, lcm
import numpy as np

# Domain of each row in the variables of the unit cube: list of (coefficients, constant), meaning a.x + c >= 0.
# The rows that are not listed are integrals over the whole cube.
DOMAIN = {
    'T1_una_directa': [((1, -1), 0)], 'T1_una_A': [((1, -1), 0)], 'T1_una_doble': [((2,), -1)],
    'T1_dist_doble': [((-2,), 1)],
    'T1_centro_C_vol_D': [((-1, -1, 0, 0), 1), ((0, 0, -1, -1), 1)],
    'T1_centro_C_vol_A': [((-1, -1, 0, 0), 1), ((0, 0, -1, -1), 1)],
    'T1_centro_C_A': [((1, 1, -1), 0), ((-1, -1, 1), 1)],
    'T1_centro_C_doble_D': [((-1, 1, 0), 0), ((-1, 1, 1), -1)],
    'T1_centro_C_doble_A': [((-1, 1, 0), 0), ((1, -1, 1), 0)],
    'T1_centro_C_doble_D_A': [((-2, 0), 1), ((0, 2), -1)],
    'T1_centro_C_doble_A_R': [((-1, 1), 0), ((2, -1), 0)],
    'T1_centro_C_doble_A_C': [((-1, 1), 0)], 'T1_centro_C_doble_A_igual': [((2,), -1)],
    'resto_T2_C_d0': [((-1, 1), 0)], 'resto_T2_C_d1': [((1, 1), -1)],
    'resto_T2_D2_DD_dd': [((1, -1), 0)], 'resto_T2_D2_DA_dd': [((1, 1), -1)]}
ZERO = ('resto_K_C', 'resto_K_D')   # the integrand is identically zero


def det(M):
    k = M.shape[1]
    if k == 1:
        return M[:, 0, 0]
    if k == 2:
        return M[:, 0, 0] * M[:, 1, 1] - M[:, 0, 1] * M[:, 1, 0]
    return sum((-1)**j * M[:, 0, j] * det(np.delete(M[:, 1:], j, axis=2)) for j in range(k))


def vertices(d, pl):
    """Homogeneous integer vertices (x, q) of {a.x + c >= 0} and their incidences with the planes."""
    pl = np.unique(pl, axis=0)
    A = pl[np.array(list(itertools.combinations(range(len(pl)), d)))]
    q = det(A[:, :, :d])
    A, q = A[q != 0], q[q != 0]
    x = np.stack([det(np.concatenate([A[:, :, :i], -A[:, :, d:], A[:, :, i + 1:d]], axis=2))
                  for i in range(d)], axis=1)
    s = np.sign(q)
    q, x = q * s, x * s[:, None]
    ok = (x @ pl[:, :d].T + q[:, None] * pl[:, d][None, :] >= 0).all(1)
    x, q = x[ok], q[ok]
    g = q.copy()
    for i in range(d):
        g = np.gcd(g, x[:, i])
    V = np.unique(np.concatenate([x // g[:, None], (q // g)[:, None]], axis=1), axis=0)
    return V, (V[:, :d] @ pl[:, :d].T + V[:, d:] * pl[:, d][None, :]) == 0


def triangulate(F, k, on, apex, out):
    """Pulling triangulation of a face of dimension k with vertex set F."""
    if k == 0:
        out.append(apex + [F[0]])
        return
    faces = {frozenset(i for i in F if on[i, p]) for p in range(on.shape[1])}
    faces = [s for s in faces if 0 < len(s) < len(F)]
    for s in faces:
        if F[0] not in s and not any(s < t for t in faces):
            triangulate(sorted(s), k - 1, on, apex + [F[0]], out)


def idet(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**j * M[0][j] * idet([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])


memory = {}


def moments(d, pl):
    V, on = vertices(d, pl)
    key = (d, V.tobytes())
    if key in memory:
        return memory[key]
    L = lcm(*[int(q) for q in V[:, d]])
    X = [[int(V[i, j]) * (L // int(V[i, d])) for j in range(d)] for i in range(len(V))]
    out = []
    triangulate(list(range(len(V))), d, on, [], out)
    D0, D1, D2 = 0, [0] * d, [[0] * d for _ in range(d)]
    for s in out:
        P = [X[i] for i in s]
        a = abs(idet([[P[t][j] - P[0][j] for j in range(d)] for t in range(1, d + 1)]))
        assert a > 0
        D0 += a
        for i in range(d):
            si = sum(p[i] for p in P)
            D1[i] += a * si
            for j in range(i + 1):
                D2[i][j] += a * (si * sum(p[j] for p in P) + sum(p[i] * p[j] for p in P))
    f = factorial(d)
    r = (Fr(D0, f * L**d), [Fr(z, f * (d + 1) * L**(d + 1)) for z in D1],
         [[Fr(D2[i][j], f * (d + 1) * (d + 2) * L**(d + 2)) for j in range(i + 1)] for i in range(d)])
    memory[key] = r
    return r


def cube(d, lo, hi):
    r = []
    for j in range(d):
        a = [0] * (d + 1)
        a[j], a[d] = 1, -lo
        b = [0] * (d + 1)
        b[j], b[d] = -1, hi
        r += [a, b]
    return r


worst, rows, cells, good = [0, 0, 0], 0, 0, True
print('row                        dim  nodes  leaves    cells  total  inside  domain  moments  '
      'volume  centroid covariance  s')
for path in sys.argv[1:]:
    fh = open(path)
    while True:
        head = fh.readline()
        if not head:
            break
        _, name, d, base, nn, num = head.split()
        d, base, nn, num, t0 = int(d), int(base), int(nn), int(num), time.time()
        nodes = [fh.readline().split() for _ in range(nn)]
        planes = {0: cube(d, -1, 1)}
        S0 = [Fr(0), Fr(0)]
        S1 = [[Fr(0)] * d for _ in range(2)]
        S2 = [[[Fr(0)] * d for _ in range(d)] for _ in range(2)]
        ev = ec = eo = 0.0
        leaves = seen = 0
        parts, volume = {}, {}
        for l in nodes:
            i, pa, side = int(l[0]), int(l[1]), int(l[2])
            if pa >= 0:
                cut = list(map(int, l[3:8]))
                planes[i] = planes[pa] + [[side * z for z in cut[:d]] + [side * cut[4]]]
            k, q = 8, d * (d + 1) // 2
            vf = float(l[k])
            cf = list(map(float, l[k + 1:k + 1 + d]))
            of = list(map(float, l[k + 1 + d:k + 1 + d + q]))
            k += 1 + d + q
            V, M1, M2 = moments(d, np.array(planes[i], dtype=np.int64))
            vn, ce = V / 2**d, [z / V for z in M1]
            ev = max(ev, abs(float((Fr(vf) - vn) / vn)))
            ec = max(ec, max(abs(float(Fr(a) - b)) for a, b in zip(cf, ce)))
            q = 0
            for a in range(d):
                for b in range(a + 1):
                    eo = max(eo, abs(float(Fr(of[q]) - (M2[a][b] / V - ce[a] * ce[b]))))
                    q += 1
            if pa >= 0:   # one polytope can be divided by different planes for different base boxes
                parts[(pa, tuple(l[3:8]))] = parts.get((pa, tuple(l[3:8])), 0) + V
            volume[i] = V
            for f in (0, 1):
                n = int(l[k])
                k += 1
                if n:
                    s1 = list(map(int, l[k:k + d]))
                    s2 = list(map(int, l[k + d:k + d + d * (d + 1) // 2]))
                    k += d + d * (d + 1) // 2
                    leaves += 1
                    seen += n
                    S0[f] += n * vn
                    q = 0
                    for a in range(d):   # x_a = (2 k_a + 1 + xi_a)/(2 base)
                        S1[f][a] += (2 * s1[a] + n) * vn + n * M1[a] / 2**d
                        for b in range(a + 1):
                            S2[f][a][b] += ((4 * s2[q] + 2 * s1[a] + 2 * s1[b] + n) * vn
                                            + ((2 * s1[a] + n) * M1[b] + (2 * s1[b] + n) * M1[a] + n * M2[a][b]) / 2**d)
                            q += 1
        for (pa, _), z in parts.items():
            assert z == volume[pa], ('division', name, pa)
        assert seen == num
        B = Fr(1, base**d)
        total = (S0[0] + S0[1]) * B
        assert total == 1, (name, total)
        for a in range(d):
            assert (S1[0][a] + S1[1][a]) * B / (2 * base) == Fr(1, 2)
            for b in range(a + 1):
                assert (S2[0][a][b] + S2[1][a][b]) * B / (4 * base**2) == (Fr(1, 3) if a == b else Fr(1, 4))
        W, w1, w2 = moments(d, np.array(cube(d, 0, 1) + [list(a) + [c] for a, c in DOMAIN.get(name, [])],
                                        dtype=np.int64))
        inside = S0[0] * B
        same = (inside == W and all(S1[0][a] * B / (2 * base) == w1[a] for a in range(d))
                and all(S2[0][a][b] * B / (4 * base**2) == w2[a][b] for a in range(d) for b in range(a + 1)))
        if name in ZERO:
            same = True
        good = good and same
        rows += 1
        cells += num
        worst = [max(worst[0], ev), max(worst[1], ec), max(worst[2], eo)]
        print(f'{name:27s} {d} {nn:6d} {leaves:7d} {num:8d}  {total}  {str(inside):>4s} {str(W):>4s}  '
              f'{"equal" if same else "DIFFERENT"}  {ev:.1e} {ec:.1e} {eo:.1e}  {time.time() - t0:.1f}', flush=True)
print('rows', rows, 'cells', cells)
print('largest errors: volume %.2e (declared 1e-14), centroid %.2e, covariance %.2e (declared 1e-13)' % tuple(worst))
good = good and rows == 49 and worst[0] < 1e-14 and worst[1] < 1e-13 and worst[2] < 1e-13
print('PASS' if good else 'FAIL')
sys.exit(0 if good else 1)
