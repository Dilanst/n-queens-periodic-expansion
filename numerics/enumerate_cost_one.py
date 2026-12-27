"""All the connected diagrams of cost one of Section 3.3, with their exact weights.

Sites, knots and one possible mark are paired in every admissible way. The identities are solved first, so that a
diagram becomes a sum over the distinct positions ("roots") of its sites, with field edges between lines of the roots,
of the free knots or of the mark. Diagrams with the same resolved form are added. Only integers and fractions are used.

Usage: python3 enumerate_cost_one.py      writes cost_one_diagrams.json and prints a summary

Each entry of the file is [form, weight] with form = [multiplicities of the roots, coincidences (root, root, family),
field edges, family of the mark or null, 1 if the mark is on an identity]. A line of a root is [root, family], a free
knot is ["L", number, family] and the mark is ["M", 0, family]. The weight includes the factor 1/2 of the mark but not
its factor 1/n."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial
import json

FAM = "RCDA"
FORM = {"R": (1, 0), "C": (0, 1), "D": (1, -1), "A": (1, 1)}
SITES = ["RCD", "RCA", "RDA", "CDA", "RCDA"]
MAX_ENDS = {0: 6, 1: 6, 2: 6, 3: 4, 4: 2}     # ends of field edges that cost one allows with q sites


def rank(rows):
    rows = [list(map(Fr, f)) for f in rows]
    r = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c] != 0:
                q = rows[i][c]/rows[r][c]
                rows[i] = [a - q*b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def blocks(ports, ends):
    """Destinations of the ports of one family: ('d', a) goes to the field, ('i', a, b) is a direct identity and
    ('n', (sites), g) is a knot joined to these sites by identities, with g ports in the field."""
    if not ports:
        yield (), 0
        return
    a, r = ports[0], ports[1:]
    if ends >= 1:
        for t, u in blocks(r, ends - 1):
            yield (("d", a),) + t, u + 1
    for j, b in enumerate(r):
        for t, u in blocks(r[:j] + r[j + 1:], ends):
            yield (("i", a, b),) + t, u
    for k in range(len(r) + 1):
        for s in combinations(r, k):
            rest = tuple(x for x in r if x not in s)
            for g in range(max(0, 3 - (k + 1)), ends + 1):
                for t, u in blocks(rest, ends - g):
                    yield (("n", (a,) + s, g),) + t, u + g


def pairings(xs):
    if not xs:
        yield ()
        return
    a, r = xs[0], xs[1:]
    for i, b in enumerate(r):
        for t in pairings(r[:i] + r[i + 1:]):
            yield ((a, b),) + t


def equation(q, x, y, F):
    v = [0]*(2*q)
    for i, s in ((x, 1), (y, -1)):
        v[2*i] += s*FORM[F][0]
        v[2*i + 1] += s*FORM[F][1]
    return v


def equations(q, bl):
    out = []
    for F in FAM:
        for b in bl[F]:
            group = b[1:] if b[0] == "i" else (b[1] if b[0] == "n" else ())
            out += [equation(q, x, y, F) for x, y in combinations(group, 2)]
    return out


MEMO = {}


def roots(q, eq):
    """Rank of the identities, and for each site the first site with the same position."""
    key = (q, tuple(sorted(map(tuple, eq))))
    if key not in MEMO:
        r, cl = rank(eq), list(range(q))
        for i in range(q):
            for j in range(i):
                if rank(eq + [equation(q, i, j, "R"), equation(q, i, j, "C")]) == r:
                    cl[i] = cl[j]
                    break
        MEMO[key] = r, cl
    return MEMO[key]


def coincidences(q, eq, r, cl):
    """Pairs of different roots that the identities place on a common line."""
    return {(x, y, F) for x, y in combinations(sorted(set(cl)), 2) for F in FAM
            if rank(eq + [equation(q, x, y, F)]) == r}


def diagrams():
    for q in range(5):
        for ds in combinations_with_replacement(SITES, q):
            sym = Fr(1)
            for c in Counter(ds).values():
                sym /= factorial(c)
            top = MAX_ENDS[q]
            by = {F: list(blocks(tuple(i for i in range(q) if F in ds[i]), top)) for F in FAM}
            for br, ur in by["R"]:
                for bc, uc in by["C"]:
                    if ur + uc > top:
                        continue
                    for bd, ud in by["D"]:
                        if ur + uc + ud > top:
                            continue
                        for ba, ua in by["A"]:
                            if ur + uc + ud + ua <= top:
                                yield from complete(q, sym, {"R": br, "C": bc, "D": bd, "A": ba}, ur + uc + ud + ua)


def complete(q, sym, bl, used):
    """Adds the free knots and the mark."""
    eq = equations(q, bl)
    r, cl = roots(q, eq) if q else (0, [])
    if 2*(r - q) + used > 2:
        return
    for m in range(3):
        if q >= 1 and m > 1 and 2*(r - q) + used + m > 2:
            continue
        for free in combinations_with_replacement([(F, l) for F in FAM for l in range(3, 7)], m):
            for mark in (None, "R", "C"):
                modes = [None] if mark is None else ["field"]
                if mark:
                    modes += [("site", j) for j, b in enumerate(bl[mark]) if b[0] == "d"]
                    modes += [("knot", j) for j, b in enumerate(bl[mark]) if b[0] == "n" and b[2] >= 1]
                    modes += [("free", j) for j, (F, l) in enumerate(free)
                              if F == mark and (j == 0 or free[j - 1] != free[j])]
                for mode in modes:
                    yield from finish(q, sym, bl, r, cl, eq, free, mark, mode)


def finish(q, sym, bl, r, cl, eq, free, mark, mode):
    xb = 1 if mode not in (None, "field") else 0
    weight, ends, joined = sym, [], []            # an end is (line, 'S' or 'K', vertex)
    for F in FAM:
        for j, b in enumerate(bl[F]):
            if b[0] == "d":
                if mode == ("site", j) and F == mark:
                    weight *= -1
                    joined.append((("S", b[1]), "M"))
                else:
                    ends.append(((cl[b[1]], F), "S", ("S", b[1])))
            elif b[0] == "i":
                weight *= -1
                joined.append((("S", b[1]), ("S", b[2])))
            else:
                g, name = b[2], ("N", F, j)
                l = len(b[1]) + g
                weight *= Fr((-1)**(l - 1)*factorial(l - 1), factorial(g))
                if mode == ("knot", j) and F == mark:
                    weight *= g
                    g -= 1
                    joined.append((name, "M"))
                joined += [(("S", s), name) for s in b[1]]
                ends += [((cl[b[1][0]], F), "K", name)]*g
    for c in Counter(free).values():
        weight /= factorial(c)
    for j, (F, l) in enumerate(free):
        name, g = ("L", j), l
        weight *= Fr((-1)**(l - 1), l)
        if mode is not None and mode[0] == "free" and mode[1] == j:
            weight *= l*free.count((F, l))
            g -= 1
            joined.append((name, "M"))
        ends += [(("L", j, F), "K", name)]*g
    if mark:
        weight /= 2
        if mode == "field":
            ends.append((("M", 0, mark), "S", "M"))
    if len(ends) % 2 or r - q - len(free) + len(ends)//2 + xb != 1:
        return
    vertices = [("S", i) for i in range(q)] + [("L", j) for j in range(len(free))] + (["M"] if mark else [])
    vertices += [("N", F, j) for F in FAM for j, b in enumerate(bl[F]) if b[0] == "n"]
    if not vertices:
        return
    shared = coincidences(q, eq, r, cl) if len(set(cl)) > 1 else set()
    for pairing in pairings(tuple(range(len(ends)))):
        parent = {v: v for v in vertices}

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        for a, b in joined:
            parent[find(a)] = find(b)
        for a, b in pairing:
            parent[find(ends[a][2])] = find(ends[b][2])
        if len({find(v) for v in vertices}) > 1:
            continue
        w, edges = weight, []
        for a, b in pairing:
            if ends[a][1] != ends[b][1]:
                w = -w
            edges.append(tuple(sorted((ends[a][0], ends[b][0]), key=str)))
        yield (tuple(sorted(Counter(cl).items())), tuple(sorted(shared)), tuple(sorted(edges, key=str)), mark, xb), w


def canonical(form):
    """The first of the forms obtained by renaming the roots."""
    mult, shared, edges, mark, xb = form
    rs, m, best = [c for c, _ in mult], dict(mult), None
    for per in permutations(range(len(rs))):
        new = dict(zip(rs, per))

        def line(x):
            return x if x[0] in ("L", "M") else (new[x[0]], x[1])
        k = (tuple(m[c] for c in sorted(rs, key=lambda c: new[c])),
             tuple(sorted(tuple(sorted((new[a], new[b]))) + (F,) for a, b, F in shared)),
             tuple(sorted((tuple(sorted((line(a), line(b)), key=str)) for a, b in edges), key=str)), mark, xb)
        if best is None or str(k) < str(best):
            best = k
    return best


if __name__ == "__main__":
    total, count = defaultdict(Fr), 0
    for form, w in diagrams():
        total[canonical(form)] += w
        count += 1
    alive = {k: v for k, v in total.items() if v != 0}
    print("connected diagrams of cost one:", count)
    print("resolved forms:", len(total), " with nonzero total weight:", len(alive))
    print("by number of roots:", dict(sorted(Counter(len(k[0]) for k in alive).items())))
    with open("cost_one_diagrams.json", "w") as fh:
        json.dump([[k, str(v)] for k, v in sorted(alive.items(), key=str)], fh)
