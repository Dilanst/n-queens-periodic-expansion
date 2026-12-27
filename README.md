# A periodic asymptotic expansion for the n-queens problem

Dilan Steven Mejia

DOI: [10.5281/zenodo.25677288](https://doi.org/10.5281/zenodo.25677288)

This repository contains the Lean 4 formalization of the main theorems of the paper.

| Folder | Contents |
|---|---|
| `lean/` | The Lean 4 project (Lean 4.19.0, Mathlib `c44e0c8`): sources, fingerprints, and a file that shows the statements and their axioms |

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
formalization covers and what it does not. The bounds for B₂ and b₃ are not formalized.

## License

The code in `lean/` is distributed under the MIT License.
