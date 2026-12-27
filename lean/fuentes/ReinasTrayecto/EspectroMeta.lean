import ReinasTrayecto.Base

namespace ReinasTrayecto
open Finset
noncomputable section
open scoped Classical

/-- Error de la aproximación lineal del logaritmo en uno. -/
def LeyLogEscalar : Prop :=
  ∀ {x c : ℝ}, 0 < c → c ≤ x →
    0 ≤ (x - 1) - Real.log x ∧ (x - 1) - Real.log x ≤ (x - 1)^2 / c

/-- Cota uniforme en la dimensión a partir de la suma de los desvíos y su energía. -/
def LeyLogEspectro : Prop :=
  ∀ {r : ℕ} {x : Fin r → ℝ} {c H : ℝ}, 0 < c → c ≤ 1 →
    (∀ i, c ≤ x i) → (∑ i, (x i - 1)) = 1 → (∑ i, (x i - 1)^2) ≤ H →
    |Real.log (∏ i, x i)| ≤ 1 + H / c

end
end ReinasTrayecto
