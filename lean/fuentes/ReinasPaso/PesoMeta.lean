import ReinasPaso.Base

namespace ReinasPaso
open Finset
noncomputable section

/-- Comparación de los pesos de una sola historia hasta el instante k.
Para P − A sólo se necesita la diferencia entre los dos extremos. -/
def LeyPesoTel : Prop :=
  ∀ {n k : ℕ} {q A P : ℕ → ℝ} {C B : ℝ}, 0 < n → k ≤ n → 0 ≤ C →
    |(P k - A k) - (P 0 - A 0)| ≤ B →
    (∀ t < k, 0 < q t ∧ |A (t+1) - A t - Real.log (q t)| ≤ C / (n:ℝ)) →
    Real.exp (-(B+C)) * (∏ t ∈ range k, q t) ≤ Real.exp (P k - P 0) ∧
    Real.exp (P k - P 0) ≤ Real.exp (B+C) * (∏ t ∈ range k, q t)

end
end ReinasPaso
