# Numerical estimates of Table 4

These programs produce the numbers of Table 4. They are estimates without error bounds, and no proof uses them. No
value of Q(n) enters the computation. Python 3 with NumPy is enough.

| File | Contents |
|---|---|
| `board.py` | The balanced Poisson masses, the field d_n and the terms d_0(n), d_1(n), d_2(n) of Section 3.2 |
| `enumerate_cost_one.py` | All the connected diagrams of cost one of Section 3.3, with exact weights |
| `cost_one_diagrams.json` | Its output: 2158 diagrams in 474 resolved forms |
| `cost_one.py` | The sum of cost one, u_1(n) = d_0(n) + T_2(n), evaluated from that list |
| `values.csv` | d_0(n) and T_2(n) = n B_1(G_n) for 24 ≤ n ≤ 167 |
| `d2_cauchy.py`, `d2_values.txt` | d_0(n), d_1(n), d_2(n) by a second method, and its output |
| `fit.py`, `fit_output.txt` | The two least-squares fits and the resulting table |

```sh
python3 fit.py                            # Table 4, less than one second
python3 enumerate_cost_one.py             # the list of diagrams, about 20 seconds
python3 cost_one.py --check 24 25 36 60   # recomputes some sums and compares them with values.csv
python3 d2_cauchy.py 24 36                # recomputes the first lines of d2_values.txt
```

The time of `cost_one.py` grows like n⁴, from a fraction of a second at n = 24 to a few minutes at n = 167. The values
in `values.csv` were first obtained with other programs, which organize the sum by loops. `cost_one.py` gives the same
numbers up to about 10⁻¹² on the boards listed in `check_output.txt`.
