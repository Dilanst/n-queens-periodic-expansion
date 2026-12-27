import ReinasExistencia.Base

namespace ReinasExistencia

def LeyFlujo : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (T : ℕ) (s : ℕ → Finset ι) (P : ℕ → ι → ℝ)
    (padre : ℕ → ι → ι) (p δ : ℝ), 0 ≤ δ → δ ≤ 1/8 →
    (∑ i ∈ s 0, Real.exp (P 0 i - p)) = 1 →
    (∀ t < T, ∀ j ∈ s (t+1), padre t j ∈ s t) →
    (∀ t < T, ∀ i ∈ s t,
      |(∑ j ∈ (s (t+1)).filter (fun j => padre t j = i),
        Real.exp (P (t+1) j - P t i)) - 1| ≤ δ / (2 * ((T:ℝ)+1))) →
    |(∑ i ∈ s T, Real.exp (P T i - p)) - 1| ≤ δ

end ReinasExistencia
