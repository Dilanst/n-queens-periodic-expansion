import ReinasGanancia.Area
import ReinasGanancia.Tri
import ReinasOperador.EnunciadosCruces

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 650000

/-- Fronteras del recorte en nodos enteros de la malla. -/
def CeldasMargen {n : ℕ} (l r : ℝ) (f : ℝ → ℝ) (g : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, let u := (j.val:ℝ)/n
               let v := ((j.val:ℝ)+1)/n
               (l ≤ u ∧ v ≤ r ∧ g j = f (((j.val:ℝ)+1/2)/n)) ∨
               ((v ≤ l ∨ r ≤ u) ∧ g j = 0)

def LeyRestoMargen : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {l r B z : ℝ} {f : ℝ → ℝ} {g : Fin n → ℝ},
    0 ≤ l → l ≤ r → r ≤ 1 → Cero l r B f → Area l r f z → CeldasMargen l r f g →
    |(1/(n:ℝ))*(∑ j, g j) - z| ≤ B / n

end
end ReinasEnergia
