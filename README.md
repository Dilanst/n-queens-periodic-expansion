# A periodic asymptotic expansion for the n-queens problem

Dilan Steven Mejia

DOI: [10.5281/zenodo.25677288](https://doi.org/10.5281/zenodo.25677288)

This repository contains the paper, the Lean 4 formalization of its main theorems, the programs of its two computer-assisted
proofs, and those that give its numerical estimates.

| Folder | Contents |
|---|---|
| `en/paper/` | The paper: LaTeX sources, which compile with XeLaTeX, and the PDF |
| `lean/` | The Lean 4 project (Lean 4.19.0, Mathlib `c44e0c8`): sources, fingerprints, and a file that shows the statements and their axioms |
| `certificate/` | The interval computation of Appendix J, which is part of the proof of Theorem 2.4 |
| `certificate_checks/` | The same computation repeated under Linux, and an exact check that its cells cover the domains |
| `ROWS.md` | Which integral of the paper each of the 49 rows of the certificate encloses |
| `b3/` | The exact integration that proves Proposition J.2, the enclosure of b₃ |
| `numerics/` | The programs and the finite values that give Table 4. They are estimates without error bounds, and no proof uses them |

## Verified results

| Result in the paper | Declaration | Hypotheses | File in `lean/fuentes/` |
|---|---|---|---|
| Theorem 2.1: the expansion at every fixed order | `Puente.finalK` | None | `PuenteK.lean`, with `Elemental.lean` |
| Theorem 2.2: the formula of c₃, with b₃ > 0 | `Puente.terceroFinal` | None | `TerceroFinal.lean`, with the statement in `Elemental3.lean` |
| The constants c₁, c₂ and K₃ as limits of finite sums | `ReinasTercero.formulaTercero` | None | `ReinasFormulas/Final.lean`, with the statement in `ReinasFormulas/Meta.lean` |
| The constants B₀ and B₂ as limits | `ReinasTercero.formulaLimites` | None | The same two files |
| Corollary 2.3: c₃ repeats with period six, and every period is a multiple of three | `Puente.periodosFinal` | None | `TerceroFinal.lean` |
| Corollary 2.3: every period is even | `Elemental.periodoPar` | B₂ ≠ 0 | `Corolario3.lean` |

All the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. Section 5.4 of the paper says what the
formalization covers and what it does not. The bounds for B₂ and b₃ are not formalized. The first is proved with the interval
computation of `certificate/`, and the second with the exact integration of `b3/`. Together they give the order of the six
residue classes:

    c₃(2) = c₃(4) < c₃(0) < c₃(1) = c₃(5) < c₃(3)

## License

The code in `lean/`, `certificate/`, `certificate_checks/`, `b3/` and `numerics/` is distributed under the MIT License.
The exception is the folder `lean/fuentes/SoporteL2/`: its three modules come from Mathlib and keep the Apache License 2.0.
