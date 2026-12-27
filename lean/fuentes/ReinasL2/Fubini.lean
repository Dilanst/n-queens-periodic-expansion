import ReinasL2.EnunciadosFubini

namespace ReinasL2
open MeasureTheory

/-- El producto separado es integrable. Multiplicarlo por el núcleo
traspuesto conserva la integrabilidad por su cota uniforme. -/
theorem productoFubini {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {H : α → α → ℝ} {M : ℝ} {f g : α → ℝ}
    (hH : Measurable (fun q : α × α => H q.1 q.2)) (hb : ∀ x y, |H x y| ≤ M)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun q : α × α => H q.2 q.1 * (g q.1 * f q.2)) (μ.prod μ) := by
  have ht : Measurable (fun q : α × α => H q.2 q.1) := hH.comp measurable_swap
  apply (hg.mul_prod hf).bdd_mul ht.aestronglyMeasurable
  exact ⟨M, fun q => by rw [Real.norm_eq_abs]; exact hb q.2 q.1⟩

theorem medibleIntegral : LeyMedibleIntegral := by
  intro α _ μ _ H M f hH _ _ hb hf
  have hi := productoFubini μ hH hb hf (integrable_const (1 : ℝ))
  simpa only [one_mul] using hi.integral_prod_left.aestronglyMeasurable

theorem simetriaIntegral : LeySimetriaIntegral := by
  intro α _ μ _ H M f g hH hs _ hb hf hg
  have hi := productoFubini μ hH hb hf hg
  calc
    _ = ∫ x, ∫ y, H y x * (g x * f y) ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      ac_rfl
    _ = ∫ y, ∫ x, H y x * (g x * f y) ∂μ ∂μ :=
      integral_integral_swap (f := fun x y => H y x * (g x * f y)) hi
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hs y x]
      ac_rfl

end ReinasL2
