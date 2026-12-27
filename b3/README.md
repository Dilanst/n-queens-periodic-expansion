# The constant b_3

This directory accompanies Proposition J.2 of *A periodic asymptotic expansion for the n-queens problem*. The program computes

    b_3 = (8 J_R + 4 J_D)/3

from the integrals (36) in rational arithmetic, and proves that 2.0030050 < b_3 < 2.0030051.

```sh
python3 b3.py        # Python 3.8 or later, standard library only; about 20 seconds
```

It reads `../certificate/candidato_M16d14.json`, the piecewise polynomial profile of Appendix J, and checks its SHA-256. A different
path can be given as an argument. The tests are assertions, so the program stops if Python runs with the option `-O`.

| File | Contents |
|---|---|
| `b3.py` | The program. Its header explains the method |
| `b3_output.txt` | Its output |

The errors of the polynomials, 3·10⁻¹⁵ for S and 5·10⁻¹⁶ for u, are an input. They are proved in Appendix J with
`../certificate/profile_input.py`, and this program does not repeat that proof. As a test, the program first integrates the unit
weight, for which J_R = 1/3, J_D = 2/3 and b_3 = 16/9.

The last line of the output is the inequality used in Corollary 2.5. It takes B_2 < −1.01 from Theorem 2.4.

No value of Q(n) enters the computation, and no number fitted to finite boards.
