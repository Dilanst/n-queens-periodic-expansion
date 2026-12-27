"""The finite sum of cost one, u_1(n) = d_0(n) + n B_1(G_n), from the list of enumerate_cost_one.py.

Usage: python3 cost_one.py n [n ...]        prints n, d_0(n), T_2(n) = n B_1(G_n), d_1(n), d_2(n)
       python3 cost_one.py --check n [...]  also compares d_0(n) and T_2(n) with values.csv

Floating-point arithmetic without error bounds. The time grows like n^4 (8 seconds for n = 72)."""
import json
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

from board import FAMILIES, Board

HERE = Path(__file__).resolve().parent
FORMS = [(k, float(Fr(v))) for k, v in json.load(open(HERE/"cost_one_diagrams.json"))]
RHOMBUS = {(0, 1, "A"), (0, 2, "C"), (0, 3, "D"), (1, 2, "D"), (1, 3, "R"), (2, 3, "A")}
SQUARE = {(0, 1, "A"), (0, 2, "C"), (0, 3, "R"), (1, 2, "R"), (1, 3, "C"), (2, 3, "D")}


def four_sites(x, shared):
    """Four different cells joined only by identities: the corners of a square or of a rhombus.

    The labels of the roots are ordered, so every figure is counted once for each sign of the step."""
    n, total = x.shape[0], 0.0
    if shared == SQUARE:
        for s in range(1, n):
            total += 2*np.sum(x[:n - s, :n - s]*x[:n - s, s:]*x[s:, :n - s]*x[s:, s:])
    elif shared == RHOMBUS:
        for s in range(1, (n - 1)//2 + 1):
            total += 2*np.sum(x[s:n - s, :n - 2*s]*x[s:n - s, 2*s:]*x[:n - 2*s, s:n - s]*x[2*s:, s:n - s])
    else:
        raise ValueError(shared)
    return total + np.sum(x**4)                  # step zero: coincident labels are included in the sums


def cost_one_sum(b):
    """B_1(G_n) of (6) in the paper: all the diagrams of cost one, with at most one mark."""
    n, x = b.n, b.x
    pl, P = b.index, x.ravel()
    B = {(F, H): b.block(F, H) for F in FAMILIES for H in FAMILIES}
    inside = {(F, H): B[F, H][pl[F], pl[H]] for F in FAMILIES for H in FAMILIES}
    cells = {F: [np.nonzero(pl[F] == l)[0] for l in range(b.length[F])] for F in FAMILIES}
    total, triple = 0.0, []
    for (mult, shared, edges, mark, _), w in FORMS:
        edges = [(tuple(p), tuple(q)) for p, q in edges]
        r = len(mult)
        if r == 4:
            total += w*four_sites(x, {tuple(s) for s in shared})
            continue
        same, loops, between = [], [], []
        for p, q in edges:
            if p[0] in (0, 1) and q[0] == p[0]:
                same.append((p, q))
            elif p[0] in ("L", "M") and q[:2] == p[:2]:
                loops.append((p, q))
            else:
                between.append((p, q))
        if r == 0:                               # only free knots and perhaps the mark
            family = {y[:2]: y[2] for e in edges for y in e}
            names = sorted(family, key=str)
            vec = {u: np.ones(b.length[family[u]]) for u in names}
            for p, q in loops:
                vec[p[:2]] = vec[p[:2]]*np.diag(B[p[2], q[2]])
            if len(names) == 1:
                v = vec[names[0]].sum()
            else:
                m = 1.0
                for p, q in between:
                    z = B[p[2], q[2]]
                    m = m*(z if p[:2] == names[0] else z.T)
                v = vec[names[0]] @ m @ vec[names[1]]
        else:
            vec = [P**m for m in mult]
            for p, q in same:
                vec[p[0]] = vec[p[0]]*inside[p[1], q[1]]
            if r == 1:                           # one root, joined to free knots or to the mark
                other = {}
                for p, q in between:
                    root, line = (p, q) if p[0] == 0 else (q, p)
                    entry = other.setdefault(line[:2], 1.0)
                    other[line[:2]] = entry*B[root[1], line[2]][pl[root[1]]]
                for p, q in loops:
                    other[p[:2]] = other[p[:2]]*np.diag(B[p[2], q[2]])[None, :]
                v = vec[0]
                for m in other.values():
                    v = v*m.sum(1)
                v = v.sum()
            elif not shared:
                ends = sorted((p[1], q[1]) if p[0] == 0 else (q[1], p[1]) for p, q in between)
                if len(ends) == 3:               # two free roots with three field edges: done below
                    triple.append((ends, w, vec[0], vec[1]))
                    continue
                (F, H), = ends
                v = np.bincount(pl[F], vec[0], b.length[F]) @ B[F, H] @ np.bincount(pl[H], vec[1], b.length[H])
            else:                                # two roots on a common line
                v = 0.0
                for c in cells[shared[0][2]]:
                    m = np.ones((len(c), len(c)))
                    for p, q in between:
                        F, H = (p[1], q[1]) if p[0] == 0 else (q[1], p[1])
                        m = m*B[F, H][np.ix_(pl[F][c], pl[H][c])]
                    v += vec[0][c] @ m @ vec[1][c]
        total += w*v/(n if mark else 1)          # the mark has weight 1/(2n)
    triple.sort(key=lambda z: str(z[0]))
    width = max(1, 6000000//(n*n))
    for i in range(0, n*n, width):
        part = slice(i, i + width)
        g = {(F, H): B[F, H][np.ix_(pl[F][part], pl[H])] for F in FAMILIES for H in FAMILIES}
        last, two = None, None
        for ends, w, p, q in triple:
            if ends[:2] != last:
                last, two = ends[:2], g[ends[0]]*g[ends[1]]
            total += w*(p[part] @ ((two*g[ends[2]]) @ q))
    return total


def row(n):
    b = Board(n)
    d = b.stationary(3)
    return d[0], n*cost_one_sum(b), d[1], d[2]


if __name__ == "__main__":
    args = sys.argv[1:]
    check = "--check" in args
    known = {}
    if check:
        args.remove("--check")
        for line in open(HERE/"values.csv"):
            a = line.split(",")
            if a[0].isdigit():
                known[int(a[0])] = float(a[1]), float(a[2])
    for n in map(int, args):
        r = row(n)
        text = "%4d  %.15f  %.15f  %.13f  %.11f" % ((n,) + r)
        if check:
            text += "   differences %.0e %.0e" % tuple(abs(r[k] - known[n][k]) for k in (0, 1))
        print(text, flush=True)
