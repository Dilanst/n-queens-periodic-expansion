import ReinasEnergia.Base

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia Filter Set
open scoped Topology Classical
noncomputable section

/-- Una misma cota y un mismo módulo en los cuatro soportes cerrados. -/
def ControlPerfil (B : ℝ) (P : Perfil) : Prop :=
  Cero 0 1 B P.fila ∧ Cero 0 1 B P.columna ∧
  Cero (-1) 1 B P.resta ∧ Cero 0 2 B P.suma

def CercaPerfil (ε : ℝ) (U P : Perfil) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, |U.fila x - P.fila x| ≤ ε) ∧
  (∀ x ∈ Icc (0:ℝ) 1, |U.columna x - P.columna x| ≤ ε) ∧
  (∀ x ∈ Icc (-1:ℝ) 1, |U.resta x - P.resta x| ≤ ε) ∧
  (∀ x ∈ Icc (0:ℝ) 2, |U.suma x - P.suma x| ≤ ε)

def LeyCompacto : Prop :=
  ∀ {U : ℕ → Perfil} {B : ℝ}, (∀ᶠ n in atTop, ControlPerfil B (U n)) →
    ∃ (l : Filter ℕ) (P : Perfil), l.NeBot ∧ l ≤ atTop ∧ ControlPerfil B P ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, CercaPerfil ε (U n) P

end
end ReinasEnergia
