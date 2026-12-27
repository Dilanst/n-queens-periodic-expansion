import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReinasTramo
open Matrix
set_option maxHeartbeats 1800000

/-- Control de un determinante complejo por una cota uniforme entrada a
entrada. Al quitar un pivote, la nueva cota es δ/(1−δ), sin pagar el
número de índices dos veces. -/
theorem detCerca {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : (r:ℝ)*δ < 1) (ha : ∀ i j, ‖(A - 1) i j‖ ≤ δ) :
    ‖A.det - 1‖ ≤ (r:ℝ)*δ / (1-(r:ℝ)*δ) := by
  induction r generalizing δ with
  | zero => simp [Matrix.det_isEmpty]
  | succ r ih =>
    rw [Nat.cast_succ] at h ⊢
    have hr : 0 ≤ (r:ℝ) * δ := by positivity
    have hd1 : 0 < 1 - δ := by linarith
    have hrd : 0 < 1 - ((r:ℝ)+1)*δ := sub_pos.mpr h
    let e : Fin r ⊕ Fin 1 ≃ Fin (r+1) := finSumFinEquiv
    let X := A.submatrix e e
    have hx (i j : Fin r ⊕ Fin 1) :
        ‖X i j - (1 : Matrix _ _ ℂ) i j‖ ≤ δ := by
      simpa only [X,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,
        e.apply_eq_iff_eq] using ha (e i) (e j)
    let p := X.toBlocks₂₂ 0 0
    have hp : ‖p - 1‖ ≤ δ := by
      simpa [p,Matrix.toBlocks₂₂,Matrix.one_apply] using hx (.inr 0) (.inr 0)
    have hpl : 1 - δ ≤ ‖p‖ := by
      have h1 := norm_sub_norm_le (1:ℂ) p
      rw [norm_one,norm_sub_rev] at h1
      linarith
    have hpu : ‖p‖ ≤ 1 + δ := by
      have h1 := norm_sub_norm_le p (1:ℂ)
      rw [norm_one] at h1
      linarith
    have hp0 : p ≠ 0 := norm_pos_iff.mp (hd1.trans_le hpl)
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => p⁻¹
    letI ip : Invertible X.toBlocks₂₂ := by
      refine ⟨P,?_,?_⟩
      · ext i j
        rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
        simpa [P,Matrix.mul_apply,p] using inv_mul_cancel₀ hp0
      · ext i j
        rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
        simpa [P,Matrix.mul_apply,p] using mul_inv_cancel₀ hp0
    let D := X.toBlocks₁₁ - X.toBlocks₁₂ * P * X.toBlocks₂₁
    have hdet : A.det = p * D.det := by
      have he := det_fromBlocks₂₂ X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
      rw [fromBlocks_toBlocks,det_fin_one] at he
      rw [← det_submatrix_equiv_self e A]
      exact he
    have hc (i j : Fin r) : ‖(D - 1) i j‖ ≤ δ / (1-δ) := by
      have h0 : ‖X.toBlocks₁₁ i j - (1 : Matrix _ _ ℂ) i j‖ ≤ δ := by
        simpa [Matrix.toBlocks₁₁,Matrix.one_apply] using hx (.inl i) (.inl j)
      have h1 : ‖X.toBlocks₁₂ i 0‖ ≤ δ := by
        simpa [Matrix.toBlocks₁₂,Matrix.one_apply] using hx (.inl i) (.inr 0)
      have h2 : ‖X.toBlocks₂₁ 0 j‖ ≤ δ := by
        simpa [Matrix.toBlocks₂₁,Matrix.one_apply] using hx (.inr 0) (.inl j)
      have h3 : ‖p‖⁻¹ ≤ (1-δ)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hd1 hpl
      simp only [D,Matrix.sub_apply,Matrix.mul_apply,Finset.univ_unique,
        Finset.sum_singleton,P,Matrix.of_apply]
      rw [sub_right_comm]
      refine (norm_sub_le _ _).trans ((add_le_add h0 (show _ ≤ δ * (1-δ)⁻¹ * δ from ?_)).trans ?_)
      · rw [norm_mul,norm_mul,norm_inv]
        exact mul_le_mul (mul_le_mul h1 h3 (by positivity) hd) h2 (norm_nonneg _) (by positivity)
      · exact le_of_eq (by field_simp; ring)
    have hstep : (r:ℝ) * (δ / (1-δ)) < 1 := by
      rw [← mul_div_assoc,div_lt_iff₀ hd1]
      linarith
    have hi := ih D (div_nonneg hd hd1.le) hstep hc
    have heq : (r:ℝ) * (δ / (1-δ)) / (1 - (r:ℝ) * (δ / (1-δ))) =
        (r:ℝ)*δ / (1-((r:ℝ)+1)*δ) := by
      have hsub : 0 < 1 - (r:ℝ) * (δ / (1-δ)) := sub_pos.mpr hstep
      apply (div_eq_div_iff hsub.ne' hrd.ne').mpr
      field_simp
      first | ring1 | left; ring
    rw [heq] at hi
    rw [hdet, show p * D.det - 1 = p * (D.det-1) + (p-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (mul_le_mul hpu hi (norm_nonneg _) (by positivity)) hp).trans ?_
    field_simp
    apply div_le_div_of_nonneg_right _ hrd.le
    nlinarith [sq_nonneg δ]

/-- En el disco más pequeño, la rama principal del logaritmo del
determinante es válida y su módulo es proporcional a r·δ. -/
theorem logDetCerca {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) {δ : ℝ}
    (hd : 0 ≤ δ) (h : (r:ℝ)*δ ≤ 1/3) (ha : ∀ i j, ‖(A - 1) i j‖ ≤ δ) :
    ‖Complex.log A.det‖ ≤ (9/4) * (r:ℝ) * δ ∧ A.det ∈ Complex.slitPlane := by
  have h0 : 0 ≤ (r:ℝ) * δ := by positivity
  have hu : (r:ℝ) * δ < 1 := by linarith
  have hb : ‖A.det - 1‖ ≤ (3/2) * ((r:ℝ) * δ) := by
    refine (detCerca A hd hu ha).trans ((div_le_iff₀ (sub_pos.mpr hu)).mpr ?_)
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  have hh : ‖A.det - 1‖ ≤ 1/2 := by linarith
  constructor
  · have hc := Complex.norm_log_one_add_half_le_self hh
    rw [show 1 + (A.det - 1) = A.det by ring] at hc
    linarith
  · apply Complex.mem_slitPlane_iff.mpr
    left
    have he := (abs_le.mp ((Complex.abs_re_le_norm (A.det - 1)).trans hh)).1
    rw [Complex.sub_re,Complex.one_re] at he
    linarith

end ReinasTramo
