import ReinasNudos.Disco
import ReinasDiscos.Ciclos

/-! Control de la rama normalizada a partir de la inversa, sin un factor de dimensión. -/
namespace ReinasNudos.Jacobi
open ReinasNudos.Disco ReinasCatalogo.Masa ReinasFisica.Coordenadas
open Finset Filter Metric
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2600

variable {s : ℕ} {C ρ R : ℝ} {x : E s} {A : Mat s} {z : ℂ}

def Qc (x : E s) (A : Mat s) (z : ℂ) := (den x A z)⁻¹ * A
def tr (x : E s) (A : Mat s) (z : ℂ) := ∑ i, Qc x A z i i * viva x i

theorem jacobi (hu : IsUnit (den x A z)) :
    HasDerivAt (fun y => (den x A y).det) ((den x A z).det * tr x A z) z := by
  let D := den x A z
  let F := D⁻¹ * base x A
  have he : (fun y => (den x A y).det) =
      fun y => D.det * (1 + (y-z) • F).det := by
    funext y
    have h : D * F = base x A := D.mul_nonsing_inv_cancel_left _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    rw [← Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,h,sub_smul]
    unfold D den
    congr 1
    abel
  have ht : F.trace = tr x A z := by
    unfold F D tr Qc base
    rw [←mul_assoc]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
  have h₀ : HasDerivAt (fun t : ℂ => (1 + t • F).det) F.trace (z-z) := by
    rw [sub_self]
    exact ReinasDiscos.derivadaEnUno F
  rw [he,←ht]
  simpa only [Function.comp_def,mul_one] using
    (h₀.comp (h := fun t : ℂ => t-z) z ((hasDerivAt_id' z).sub_const z)).const_mul D.det

theorem sinCociente (hu : IsUnit (den x A z)) (i j : Lado s) :
    Qc x A z i j = A i j - ∑ t, A i t * viva x t * K x A z t j := by
  have h : den x A z * Qc x A z = A :=
    (den x A z).mul_nonsing_inv_cancel_left A ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have he : base x A * K x A z = (z • base x A) * Qc x A z := by
    unfold K Qc
    rw [Matrix.mul_smul, Matrix.mul_smul,smul_mul_assoc]
  rw [den,add_mul,one_mul,←he] at h
  have e := congrArg (fun M : Mat s => M i j) h
  simp only [Matrix.add_apply,Matrix.mul_apply] at e
  simp only [base,Matrix.mul_diagonal] at e
  exact eq_sub_of_add_eq e

def mayor (R C ρ : ℝ) := C + 3*C*precio R C ρ

theorem control (hs : 0 < s) (hc : 1 ≤ C) (hr : 1 ≤ R)
    (h : ∑ t, ‖viva x t‖ ≤ 3*s) (ha : ∀ i j, ‖A i j‖ ≤ C/s)
    (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R) (i j : Lado s) :
    ‖Qc x A z i j‖ ≤ mayor R C ρ / s := by
  have hp := precioUno hr hc hg
  have h₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have hp' : 0 < precio R C ρ := by linarith
  have hc' : 0 ≤ C := by linarith
  rw [sinCociente (unidad hop hg hz)]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ C/s + ∑ t, ‖viva x t‖ * ((C/s) * (precio R C ρ / s)) := by
      refine add_le_add (ha i j) ((norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_))
      rw [norm_mul,norm_mul,mul_comm ‖A i t‖,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i t) (entrada hs hc' h ha hop hg hz t j) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    _ ≤ C/s + (3*s) * ((C/s) * (precio R C ρ / s)) := by
      rw [←sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by unfold mayor;field_simp;ring

theorem traza (hs : 0 < s) (hc : 1 ≤ C) (hr : 1 ≤ R)
    (h : ∑ t, ‖viva x t‖ ≤ 3*s) (ha : ∀ i j, ‖A i j‖ ≤ C/s)
    (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R) :
    ‖tr x A z‖ ≤ 3 * mayor R C ρ := by
  have hp := precioUno hr hc hg
  have h₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have hp' : 0 < precio R C ρ := by linarith
  have hc' : 0 ≤ C := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t, mayor R C ρ / s * ‖viva x t‖ := by
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (control hs hc hr h ha hop hg hz t t) (norm_nonneg _)
    _ ≤ mayor R C ρ / s * (3*s) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left h (by unfold mayor;positivity)
    _ = _ := by field_simp;ring

theorem logaritmo {F : ℂ → ℂ} (hu : IsUnit (den x A z))
    (hf : DifferentiableAt ℂ F z)
    (he : ∀ᶠ t : ℂ in 𝓝 z, Complex.exp (-2 * F t) = (den x A t).det) :
    deriv F z = -(tr x A z)/2 := by
  have hd := (hf.hasDerivAt.const_mul (-2)).cexp
  have he' : (fun t => Complex.exp (-2 * F t)) =ᶠ[𝓝 z] (fun t => (den x A t).det) := he
  have h : Complex.exp (-2 * F z) * (-2 * deriv F z) = (den x A z).det * tr x A z :=
    hd.unique ((jacobi hu).congr_of_eventuallyEq he')
  have hval : Complex.exp (-2 * F z) = (den x A z).det := he'.self_of_nhds
  rw [hval] at h
  have hne := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have h₁ := mul_left_cancel₀ hne h
  linear_combination (-1/2:ℂ) * h₁

theorem uniforme (hs : 0 < s) (hc : 1 ≤ C) (hr : 1 ≤ R)
    (h : ∑ t, ‖viva x t‖ ≤ 3*s) (ha : ∀ i j, ‖A i j‖ ≤ C/s)
    (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1)
    {F : ℂ → ℂ} (hf : ∀ t ∈ closedBall (0:ℂ) R, DifferentiableAt ℂ F t) (hf₀ : F 0 = 0)
    (he : ∀ t ∈ closedBall (0:ℂ) R, ∀ᶠ y : ℂ in 𝓝 t,
      Complex.exp (-2 * F y) = (den x A y).det) (hz : ‖z‖ ≤ R) :
    ‖F z‖ ≤ 3 * mayor R C ρ / 2 * ‖z‖ := by
  have hd (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R) : ‖deriv F t‖ ≤ 3 * mayor R C ρ / 2 := by
    have ht' := mem_closedBall_zero_iff.mp ht
    rw [logaritmo (unidad hop hg ht') (hf t ht) (he t ht),norm_div,norm_neg,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact div_le_div_of_nonneg_right (traza hs hc hr h ha hop hg ht') (by norm_num)
  have h₀ : (0:ℂ) ∈ closedBall (0:ℂ) R := mem_closedBall_self (by linarith)
  have h₁ := Convex.norm_image_sub_le_of_norm_deriv_le hf hd
    (convex_closedBall (0:ℂ) R) h₀ (mem_closedBall_zero_iff.mpr hz)
  simpa only [hf₀,sub_zero] using h₁

end
end ReinasNudos.Jacobi
