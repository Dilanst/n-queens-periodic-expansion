import ReinasLimites.Base
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Una cota común para la norma, las derivadas en cada pieza y las paredes. -/
def combina (B D : ℝ) := B + D + 4*B*D

def LeyCombinaNoNeg : Prop :=
  ∀ {B D : ℝ}, 0 ≤ B → 0 ≤ D → 0 ≤ combina B D

def LeyTramoMul : Prop :=
  ∀ {B D : ℝ} {f g : ℝ → ℝ}, tramo B f → tramo D g →
    tramo (combina B D) (fun x => f x * g x)

def LeyTramoLado : Prop := tramo 2 (fun x => 1-x)

def LeyTramoUno : Prop := tramo 2 (fun _ => 1)

/-- El mayorante se elige antes de las dos rectas de la sección,
incluidas las rectas que coinciden con una pared o un extremo. -/
def LeyFisicoTramo : Prop :=
  ∀ {P : Perfil}, Fisico P → ∃ B : ℝ, 0 ≤ B ∧ ∀ {s t r q : ℝ},
    lado s t → lado r q → tramo B (fun x => pesoR P (s*x+t) (r*x+q))

end
end ReinasLimites
