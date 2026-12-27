"""Table 4 of the paper from values.csv and d2_values.txt.

1. d_2 = lim d_2(n): least squares in 1, n^-2, n^-3, n^-4 on boards whose side is a multiple of twelve.
2. A_{1,2}(n): least squares for n^3 u_1(n), 36 <= n <= 167, with u_1(n) = d_0(n) + T_2(n). The coefficients of h^2,
   h^3 and h^4 depend on n mod 6, mod 12 and mod 12, and those of h^4 and h^5 also on n mod 5. The class n mod 6 of the
   coefficient of h^2 and the absence of a term in h are taken from the theorems of the paper.

These are numerical estimates without error bounds. They are not used in any proof. No value of Q(n) is used."""
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
u, d2 = {}, {}
for line in open(HERE/"values.csv"):
    a = line.split(",")
    if a[0].isdigit():
        u[int(a[0])] = float(a[1]) + float(a[2])
for line in open(HERE/"d2_values.txt"):
    a = line.split()
    if a and a[0].isdigit() and a[1] == "0.03":
        d2[int(a[0])] = float(a[5])

n = np.array([m for m in sorted(d2) if m >= 48], float)
X = np.array([n**0, n**-2, n**-3, n**-4]).T
limit = np.linalg.lstsq(X, np.array([d2[int(m)] for m in n]), rcond=None)[0][0]
print("d_2 = %.5f" % limit)


def model(n):
    s, t = n/100, 100/n
    row = [s**3] + [s*(n % 6 == r) for r in range(6)]
    row += [float(n % 12 == r) for r in range(12)] + [t*(n % 12 == r) for r in range(12)]
    for j in (1, 2):
        row += [t**j*(n % 5 == q) for q in range(1, 5)]
    return row


side = [m for m in sorted(u) if m >= 36]
c, _, rank, _ = np.linalg.lstsq(np.array([model(m) for m in side]), np.array([m**3*u[m] for m in side]), rcond=None)
A = c[1:7]/100                                    # A_{1,2}(n) for n mod 6 = 0, ..., 5
print("boards %d, unknowns %d, rank %d" % (len(side), len(c), rank))
print("B_0 = %.4f   B_2 = %.4f   b_3 = %.4f" % (A.mean(), (A[0] + A[2] + A[4] - A[1] - A[3] - A[5])/6,
                                                (A[0] - (A[2] + A[4])/2 + A[3] - (A[1] + A[5])/2)/2))
print("c_3(n) - tau_4 for n mod 6 = 0, ..., 5:", "  ".join("%.3f" % (limit + a) for a in A))
