import Mathlib.MeasureTheory.Integral.Prod

namespace ReinasL2
open MeasureTheory

/-- Medibilidad de la acción escalar sobre una función integrable. -/
def LeyMedibleIntegral : Prop :=
  ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {H : α → α → ℝ} {M : ℝ} {f : α → ℝ},
    Measurable (fun q : α × α => H q.1 q.2) → (∀ x y, H x y = H y x) →
    0 ≤ M → (∀ x y, |H x y| ≤ M) → Integrable f μ →
    AEStronglyMeasurable (fun x => ∫ y, H y x * f y ∂μ) μ

/-- La simetría puntual del núcleo se transmite al emparejamiento integral. -/
def LeySimetriaIntegral : Prop :=
  ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {H : α → α → ℝ} {M : ℝ} {f g : α → ℝ},
    Measurable (fun q : α × α => H q.1 q.2) → (∀ x y, H x y = H y x) →
    0 ≤ M → (∀ x y, |H x y| ≤ M) → Integrable f μ → Integrable g μ →
    (∫ x, (∫ y, H y x * f y ∂μ) * g x ∂μ) =
      ∫ x, f x * (∫ y, H y x * g y ∂μ) ∂μ

end ReinasL2
