"""The constant b_3 = (8 J_R + 4 J_D)/3 of Theorem 2.2, enclosed in rational arithmetic (Proposition J.2).

The profile is p(r,c) = S(r) S(c) u(|r-c|) u(|r+c-1|), with S(1-x) = S(x). The file candidato_M16d14.json of the directory
certificate gives polynomials of degree fourteen for S on [0,1/2] and for u on [0,1], one on each interval of width 1/16.
Appendix J proves that their errors are at most 3e-15 for S and 5e-16 for u. That proof is not repeated here.

Each integrand of (36) is a product of four values of p, that is, of sixteen values of S and u. Their arguments are
constant or move with slope 1 or -1, so every change of polynomial occurs at a multiple of 1/48. On each interval of
length 1/48 the product is a polynomial of degree at most 224, and it is integrated exactly.

The polynomials are at least 1 (S) and 1/6 (u), which is checked below with Bernstein coefficients. The relative error of
each factor is therefore at most 3e-15, and the error of the sixteen factors is a factor between (1-3e-15)^16 and
(1+3e-15)^16.

Python 3.8 or later, standard library only.      Usage: python3 b3.py [path of candidato_M16d14.json]"""
import hashlib
import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("The assertions of this program must be enabled")

DIGEST = "25d0bae0401917dc8c165890557ac9c05fd13754e89b2df720b54f06ceb36816"
DEGREE, PANELS, GRID = 14, 16, 48
THIRD = F(1, 3)


def times(a, b):
    r = [F(0)]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x*y
    return r


def interpolant(values):
    """Coefficients in t of the polynomial of degree 14 with the given values at t = 0, 1/14, ..., 1 (Newton's form)."""
    d, n = list(values), DEGREE
    for k in range(1, n + 1):
        for i in range(n, k - 1, -1):
            d[i] = (d[i] - d[i - 1])*F(n, k)
    r = [d[n]]
    for k in range(n - 1, -1, -1):
        r = times(r, [F(-k, n), F(1)])
        r[0] += d[k]
    for i, v in enumerate(values):
        assert sum(c*F(i, n)**k for k, c in enumerate(r)) == v
    return r


def composed(p, a, b):
    """Coefficients in t of p(a + b t)."""
    r = [p[-1]]
    for c in reversed(p[:-1]):
        r = times(r, [a, b])
        r[0] += c
    return r


def smallest(p, parts=4):
    """A lower bound of p on [0,1], from its Bernstein coefficients on equal subintervals."""
    low = []
    for i in range(parts):
        q = composed(p, F(i, parts), F(1, parts))
        n = len(q) - 1
        low.append(min(sum(q[j]*F(comb(k, j), comb(n, j)) for j in range(k + 1)) for k in range(n + 1)))
    return min(low)


class Function:
    """A function given by one polynomial on each interval of width 1/16."""

    def __init__(self, values):
        assert (len(values) - 1) % DEGREE == 0
        self.pieces = [interpolant(values[i:i + DEGREE + 1]) for i in range(0, len(values) - 1, DEGREE)]

    def along(self, x0, x1):
        """Coefficients in t of the function at x0 + (x1 - x0) t, 0 <= t <= 1, on a segment inside one interval."""
        i = min(int((x0 + x1)/2*PANELS), len(self.pieces) - 1)
        a, b = x0*PANELS - i, x1*PANELS - i
        assert 0 <= min(a, b) and max(a, b) <= 1
        return composed(self.pieces[i], a, b - a)


def density(S, u, start, end):
    """Coefficients in t of p along the segment from one point of the square to another."""
    (r0, c0), (r1, c1) = start, end
    result = [F(1)]
    for f, x0, x1 in ((S, r0, r1), (S, c0, c1), (u, r0 - c0, r1 - c1), (u, r0 + c0 - 1, r1 + c1 - 1)):
        if f is S:
            if x0 + x1 > 1:
                x0, x1 = 1 - x0, 1 - x1
        elif x0 + x1 < 0:
            x0, x1 = -x0, -x1
        result = times(result, f.along(x0, x1))
    return result


def integral(S, u, points, length):
    """Exact integral over [0, length] of the product of p at the four points, which depend on the variable."""
    total, steps = F(0), int(length*GRID)
    assert steps == length*GRID
    for j in range(steps):
        x0, x1 = F(j, GRID), F(j + 1, GRID)
        product = [F(1)]
        for start, end in zip(points(x0), points(x1)):
            product = times(product, density(S, u, start, end))
        total += sum(F(c)/(k + 1) for k, c in enumerate(product))/GRID
    return total


def J_R(S, u):
    return integral(S, u, lambda c: ((2*THIRD, c), (2*THIRD, c + 2*THIRD), (F(0), c), (F(1), c + THIRD)), THIRD)


def J_D(S, u):
    return integral(S, u, lambda r: ((r, THIRD), (r + THIRD, 2*THIRD), (r, F(1)), (r + THIRD, F(0))), 2*THIRD)


def shown(x, up, places=13):
    """Decimal form, rounded down or up."""
    n = x*10**places
    n = -((-n.numerator)//n.denominator) if up else n.numerator//n.denominator
    return "%d.%0*d" % (n//10**places, places, n % 10**places)


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent/"certificate"/"candidato_M16d14.json"
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, "unexpected input"
    data = json.loads(raw)
    unit = int(data["escala"])
    S, u = (Function([F(int(v), unit) for v in data["valores"][name]]) for name in ("S", "u"))
    assert len(S.pieces) == PANELS//2 and len(u.pieces) == PANELS

    one = (Function([F(1)]*(DEGREE*PANELS//2 + 1)), Function([F(1)]*(DEGREE*PANELS + 1)))
    assert J_R(*one) == F(1, 3) and J_D(*one) == F(2, 3)
    print("unit weight: J_R = 1/3, J_D = 2/3, b_3 = %s" % ((8*J_R(*one) + 4*J_D(*one))/3))

    low_S, low_u = min(map(smallest, S.pieces)), min(map(smallest, u.pieces))
    assert low_S >= 1 and low_u >= F(1, 6)
    print("the polynomials satisfy S >= 1 and u >= 1/6")
    relative = max(F(3, 10**15)/1, F(5, 10**16)*6)
    down, up = (1 - relative)**16, (1 + relative)**16

    jr, jd = J_R(S, u), J_D(S, u)
    b = (8*jr + 4*jd)/3
    for name, value in (("J_R", jr), ("J_D", jd), ("b_3", b)):
        print("%s in [%s, %s]" % (name, shown(value*down, False), shown(value*up, True)))
    assert F("2.0030050") < b*down and b*up < F("2.0030051")
    print("2.0030050 < b_3 < 2.0030051")
    assert b*up + 2*F("-1.01") < 0
    print("b_3 + 2 B_2 < 0 for every B_2 < -1.01")


if __name__ == "__main__":
    main()
