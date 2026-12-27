import ReinasExistencia.Base

namespace ReinasExistencia

def LeyParada : Prop :=
  ∀ {ι : Type} (s : Finset ι) (q P : ι → ℝ) (H : ι → Prop) [DecidablePred H]
    (p δ : ℝ), 0 ≤ δ → δ ≤ 1/8 →
    (∀ i ∈ s, 0 ≤ q i) →
    |(∑ i ∈ s, Real.exp (P i - p)) - 1| ≤ δ →
    (∀ i ∈ s, H i → |q i * Real.exp (-P i) - 1| ≤ δ) →
    (∑ i ∈ s, if H i then 0 else Real.exp (P i - p) * (1 + q i * Real.exp (-P i))) ≤ δ →
    0 < (∑ i ∈ s, q i) ∧ |Real.log (∑ i ∈ s, q i) - p| ≤ 8*δ

end ReinasExistencia
