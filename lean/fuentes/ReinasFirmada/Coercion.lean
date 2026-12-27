import ReinasDoble.Tubo

/-! Cota de la inversa en norma de filas a partir de una brecha cuadrática.
Se ensaya la forma sobre una fila de la diferencia con la identidad. -/
namespace ReinasFirmada
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos ReinasDoble.Equilibrio
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 1700

variable {ι : Type} [Fintype ι] {A H : Matrix ι ι ℂ} {γ r t : ℝ}

def Coerciva (A : Matrix ι ι ℂ) (γ : ℝ) : Prop :=
  ∀ v : ι → ℂ, γ * ∑ j, ‖v j‖ ^ 2 ≤ ∑ j, (A.vecMul v j * conj (v j)).re

theorem coercivaReal (M : Matrix ι ι ℝ) (e : ∀ i j, A i j = (M i j : ℂ))
    (h : ∀ v : ι → ℝ, γ * ∑ j, (v j)^2 ≤ ∑ j, M.vecMul v j * v j) :
    Coerciva A γ := by
  intro v
  let x : ι → ℝ := fun j => (v j).re
  let y : ι → ℝ := fun j => (v j).im
  have ha (j : ι) : ‖v j‖^2 = (x j)^2 + (y j)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [x,y,sq]
  have hb (j : ι) : (A.vecMul v j * conj (v j)).re =
      M.vecMul x j * x j + M.vecMul y j * y j := by
    simp only [Matrix.vecMul,dotProduct,e,Complex.mul_re,Complex.mul_im,
      Complex.re_sum,Complex.im_sum,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,x,y,mul_zero,zero_add,sub_zero,mul_neg,sub_neg_eq_add]
  simp only [ha,hb,sum_add_distrib,mul_add]
  exact add_le_add (h x) (h y)

theorem coercivaTramo {M : Matrix ι ι ℂ} (ha : Coerciva A γ) (hh : Coerciva H γ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : ∀ i j, M i j = ((1-t:ℝ):ℂ) * A i j + (t:ℂ) * H i j) : Coerciva M γ := by
  intro v
  have ev (j) : M.vecMul v j = ((1-t:ℝ):ℂ) * A.vecMul v j + (t:ℂ) * H.vecMul v j := by
    simp only [Matrix.vecMul,dotProduct,e,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have ew (j) : (M.vecMul v j * conj (v j)).re =
      (1-t) * (A.vecMul v j * conj (v j)).re + t * (H.vecMul v j * conj (v j)).re := by
    rw [ev,add_mul,mul_assoc,mul_assoc (t:ℂ),Complex.add_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [ew,sum_add_distrib,← mul_sum]
  refine le_trans ?_
    (add_le_add (mul_le_mul_of_nonneg_left (ha v) (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left (hh v) ht))
  exact le_of_eq (by ring)

variable [DecidableEq ι]

theorem coercivaOrigen (hγ : γ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (u : ι → ℂ) (hu : ∀ j, conj (u j) = u j) :
    Coerciva (1 + proyUno u s) γ := by
  intro v
  let a := ∑ j, v j * u j
  have he (j) : (proyUno u s).vecMul v j = a * (u j / (2*(s:ℂ))) := by
    simp only [Matrix.vecMul,dotProduct,proyUno,a,sum_mul,mul_assoc]
  have hf : ∑ j, (proyUno u s).vecMul v j * conj (v j) = a * conj a / (2*(s:ℂ)) := by
    conv_rhs => arg 1; arg 2; unfold a; rw [map_sum]
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro j _
    rw [he,map_mul,hu]
    ring
  have hp : 0 ≤ (a * conj a / (2*(s:ℂ))).re := by
    rw [Complex.mul_conj,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
      ← Complex.ofReal_div,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    positivity
  simp only [Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply,add_mul,Complex.add_re,
    sum_add_distrib]
  have hr : (∑ j, ((proyUno u s).vecMul v j * conj (v j)).re) ≥ 0 := by
    rw [← Complex.re_sum,hf]
    exact hp
  apply le_add_of_le_of_nonneg _ hr
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact mul_le_of_le_one_left (by positivity) hγ

theorem detCoerciva (hγ : 0 < γ) (ha : Coerciva A γ) : A.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.vecMul_injective_iff_isUnit]
  intro v w h
  have hc := ha (v-w)
  simp only [Matrix.sub_vecMul,h,sub_self,Pi.zero_apply,zero_mul,Complex.zero_re,sum_const_zero]
    at hc
  funext j
  by_contra hne
  have hj : 0 < ‖(v-w) j‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have hsum := lt_of_lt_of_le hj (single_le_sum
    (s:=univ) (f:=fun k => ‖(v-w) k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j))
  exact not_le_of_gt (mul_pos hγ hsum) hc

theorem filasCoerciva (hγ : 0 < γ) (ha : Coerciva A γ)
    (hr : 0 ≤ r) (hf : ∀ i j, ‖(1-A) i j‖ ≤ r) :
    filasC A⁻¹ (1 + Fintype.card ι * r / γ) := by
  intro i
  let v := fun j => (A⁻¹ - 1) i j
  have he (j) : A.vecMul v j = (1-A) i j := by
    change ((A⁻¹-1)*A) i j = _
    rw [sub_mul,one_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (detCoerciva hγ ha))]
  let S := ∑ j, ‖v j‖
  have hc : γ * ∑ j, ‖v j‖^2 ≤ r * S := by
    refine (ha v).trans ?_
    unfold S
    rw [mul_sum]
    refine sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
    rw [he,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hf i j) (norm_nonneg _)
  have hs : S ≤ Fintype.card ι * r / γ := by
    rcases le_or_gt S 0 with h|h
    · exact h.trans (by positivity)
    have he' : S^2 ≤ Fintype.card ι * ∑ j, ‖v j‖^2 := by
      simpa [S] using
        (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun j => ‖v j‖))
    apply (le_div_iff₀ hγ).mpr
    refine le_of_mul_le_mul_left ?_ h
    calc
      _ = γ*S^2 := by ring
      _ ≤ γ * (Fintype.card ι * ∑ j, ‖v j‖^2) := mul_le_mul_of_nonneg_left he' hγ.le
      _ = Fintype.card ι * (γ * ∑ j, ‖v j‖^2) := by ring
      _ ≤ Fintype.card ι * (r*S) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hv (j) : A⁻¹ i j = (1:Matrix ι ι ℂ) i j + v j := by
    simp only [v,Matrix.sub_apply]; ring
  calc
    _ ≤ ∑ j, (‖(1:Matrix ι ι ℂ) i j‖ + ‖v j‖) := by
      apply sum_le_sum
      intro j _
      rw [hv]
      exact norm_add_le _ _
    _ = 1 + S := by simp [S,Matrix.one_apply,apply_ite norm,sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl hs

end
end ReinasFirmada
