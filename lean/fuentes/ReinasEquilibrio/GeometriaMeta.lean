import ReinasEquilibrio.Base
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

def LeyHueco : Prop :=
  ∀ {n : ℕ}, 128 ≤ n → ∀ (F : Fin n → Fin n → Fin (2*n)), (F = idD ∨ F = idA) →
  ∀ (v : Fin (2*n) → ℝ), (∀ k, 0 ≤ v k) → (∀ k, v k ≤ 9000) →
  (n:ℝ)*(∑ k, v k) ≤ (∑ i, ∑ j, v (F i j)) + 4*(n:ℝ)^2 →
  ∑ k, v k ≤ 1500*(n:ℝ)
end
end ReinasEquilibrio
