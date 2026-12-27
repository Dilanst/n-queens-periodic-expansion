import ReinasEnergia.CompactoMeta
import ReinasEnergia.Objetivo
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter

/-- Se pide sólo el signo débil a la aproximación. -/
def PositivoDebil (P : Perfil) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P.fila x) ∧
  (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P.columna x) ∧
  (∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ P.resta x) ∧
  (∀ x ∈ Icc (0:ℝ) 2, 0 ≤ P.suma x)

def Aproximantes (U : ℕ → Perfil) (B : ℝ) : Prop :=
  (∀ᶠ n in atTop, ControlPerfil B (U n) ∧ PositivoDebil (U n)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Margenes n (U n) ε

def LeyLimiteFisico : Prop :=
  ∀ {U B}, Aproximantes U B →
    ∃ (l : Filter ℕ) (P : Perfil), l.NeBot ∧ l ≤ atTop ∧ ControlPerfil B P ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, CercaPerfil ε (U n) P) ∧ Fisico P

def LeyCriterio : Prop :=
  (∃ P, Fisico P) ↔ ∃ U B, Aproximantes U B

end
end ReinasEnergia
