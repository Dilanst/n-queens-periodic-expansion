# Lean formalization

2232 modules, in the folder `fuentes`. Lean 4.19.0 and Mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The
names and the comments are in Spanish.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed, run from this folder:

```sh
python3 check_sources.py             # compares the sources with fuentes.sha256 and checks the imports
lake exe cache get                   # downloads the compiled Mathlib
lake build                           # compiles the 2232 modules
lake env lean Comprobacion.lean      # shows the statements and their axioms
```

For each theorem the last command must print

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

which are the three standard axioms of Lean. The compilation is long. Some modules need several minutes and several gigabytes of
memory.

[lean4checker](https://github.com/leanprover/lean4checker), at the tag `v4.19.0`, sends again to the kernel every declaration
on which a module depends, including those of Mathlib:

```sh
lake env <path>/lean4checker --fresh TerceroFinal
```

## Where to start

The statements that matter can be read without the rest of the project.

- `Elemental.lean` depends only on Mathlib. It defines the number of placements, the entropy H_n, its maximizer and the number ℓ_n.
- `Elemental3.lean` adds the continuous profile and the integrals J_R and J_D, and states the formula of c₃.
- `ReinasFormulas/Meta.lean` states the two results on the constants, `formulaTercero` and `formulaLimites`.
- `PuenteK.lean`, `TerceroFinal.lean`, `ReinasFormulas/Final.lean` and `Corolario3.lean` contain the theorems.

The comments call the papers of the series by number: 2 is *Completability of the final layers in the n-queens problem*, 5 is
*The 1/n correction to the canonical n-queens predictor*, and 6 is *The
1/n² correction to the canonical n-queens predictor*. References such as `thm:third` or `cor:mesh-cost` are labels of the LaTeX
sources.

## Origin of the modules

The 536 modules listed in `previous_modules.txt` are identical to those of the formalization of *Completability of the final
layers in the n-queens problem*, in the folder `es/lean_completabilidad_ultimas_capas/fuentes` of
[n-queens-last-layers](https://github.com/Dilanst/n-queens-last-layers).

The three modules in the folder `fuentes/SoporteL2` come from Mathlib, at the same revision, and keep its license, Apache 2.0, which
is in that folder. `Continuas.lean` and `Interior.lean` are identical to the files `LpSpace/ContinuousFunctions.lean` and
`StronglyMeasurable/Inner.lean` of `Mathlib/MeasureTheory/Function`. `L2Space.lean` is the file with the same name, with two imports
changed.
