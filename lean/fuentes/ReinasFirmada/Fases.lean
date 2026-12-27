import ReinasRefina.MarcosMomentos
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

namespace ReinasFirmada.Fases
open Finset MeasureTheory ReinasDoble.Borde ReinasRefina.Marcos MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

local instance periodo : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- El período uno evita toda constante angular en la medida producto. -/
abbrev Angulo := AddCircle (1:ℝ)
abbrev Toro (s : ℕ) := Fin s → Angulo

variable {s : ℕ} {e : ℤ}

theorem volumenUno : IsProbabilityMeasure (volume : Measure Angulo) :=
  ⟨by rw [AddCircle.measure_univ,ENNReal.ofReal_one]⟩

theorem probabilidad (s : ℕ) : IsProbabilityMeasure (volume : Measure (Toro s)) := by
  letI := volumenUno
  infer_instance

def fourier (e : ℤ) (t : Angulo) : ℂ := AddCircle.toCircle (e • t)

theorem fourier_zero {x : Angulo} : fourier 0 x = 1 := by
  rw [fourier,zero_smul,AddCircle.toCircle_zero,Circle.coe_one]

theorem fourier_add {m n : ℤ} {x : Angulo} :
    fourier (m+n) x = fourier m x * fourier n x := by
  rw [fourier,add_smul,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

theorem fourier_neg {e : ℤ} {x : Angulo} : fourier (-e) x = conj (fourier e x) := by
  have h : AddCircle.toCircle ((-e) • x) = (AddCircle.toCircle (e • x))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← AddCircle.toCircle_add,neg_smul,neg_add_cancel,
      AddCircle.toCircle_zero]
  rw [fourier,h,Circle.coe_inv_eq_conj]
  rfl

theorem medioPeriodo {k : ℤ} (hk : k ≠ 0) (x : Angulo) :
    fourier k (x + ↑((1:ℝ)/2/k)) = -fourier k x := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hv : (AddCircle.toCircle (k • (↑((1:ℝ)/2/k) : Angulo)):ℂ) = -1 := by
    rw [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul,AddCircle.toCircle_apply_mk,Circle.coe_exp]
    rw [show 2 * Real.pi / 1 * ((k:ℝ) * (1/2/k)) = Real.pi by field_simp; ring,
      Complex.exp_pi_mul_I]
  rw [fourier,smul_add,AddCircle.toCircle_add,Circle.coe_mul,hv,mul_neg_one]
  rfl

/-- Los dos signos usan las mismas coordenadas del toro. -/
def fases (e : ℤ) (θ : Toro s) (j : Fin s) : ℂ := fourier e (θ j)

theorem modulo (e : ℤ) (θ : Toro s) (j : Fin s) : ‖fases e θ j‖ = 1 := Circle.norm_coe _

theorem opuesta (e : ℤ) : inversa (fases (s:=s) e) = fases (-e) := by
  funext θ j
  exact fourier_neg.symm

theorem potencias (e : ℤ) (m : ℕ) (t : Angulo) :
    fourier e t ^ m = fourier ((m:ℤ)*e) t := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,fourier_zero]
  | succ m ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,fourier_add]

/-- Trasladar medio período del modo no nulo anula su integral. Es una
    identidad para todo grado, sin truncar las potencias de la fase. -/
theorem ortogonal (he : e ≠ 0) (m n : ℕ) :
    (∫ t : Angulo, (fourier e t)^m * (conj (fourier e t))^n) =
      if m = n then 1 else 0 := by
  simp_rw [← map_pow,potencias,← fourier_neg,← fourier_add]
  by_cases h : m = n
  · subst n
    letI := volumenUno
    rw [if_pos rfl]
    simp only [add_neg_cancel,fourier_zero]
    simp
  · rw [if_neg h]
    have hn : (m:ℤ)*e + -((n:ℤ)*e) ≠ 0 := by
      intro hn
      have hh : (m:ℤ)*e = (n:ℤ)*e := sub_eq_zero.mp hn
      exact h (by exact_mod_cast mul_right_cancel₀ he hh)
    exact integral_eq_zero_of_add_right_eq_neg (μ:=(volume : Measure Angulo))
      (medioPeriodo hn)

def angular (e : ℤ) (w : ℝ) (m n : ℕ) (t : Angulo) : ℂ :=
  ((Real.sqrt w:ℂ) * fourier e t)^m * ((Real.sqrt w:ℂ) * conj (fourier e t))^n

def paridad (w : ℝ) (m n : ℕ) : ℂ := if m = n then (w:ℂ)^m else 0

theorem angularIntegrable (e : ℤ) (w : ℝ) (m n : ℕ) :
    Integrable (angular e w m n) := by
  have h : Continuous (angular e w m n) := by
    have hf (k : ℤ) : Continuous (fourier k) :=
      continuous_induced_dom.comp (AddCircle.continuous_toCircle.comp (continuous_zsmul k))
    unfold angular
    simp_rw [← fourier_neg]
    exact ((continuous_const.mul (hf e)).pow m).mul
      ((continuous_const.mul (hf (-e))).pow n)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem promedio (he : e ≠ 0) {w : ℝ} (hw : 0 ≤ w) (m n : ℕ) :
    (∫ t, angular e w m n t) = paridad w m n := by
  have h : angular e w m n = fun t : Angulo =>
      ((Real.sqrt w:ℂ)^m * (Real.sqrt w:ℂ)^n) *
        ((fourier e t)^m * (conj (fourier e t))^n) := by
    funext t
    rw [angular,mul_pow,mul_pow]
    ring
  rw [h,integral_const_mul,ortogonal he,paridad]
  split_ifs with hm
  · subst n
    rw [mul_one,← mul_pow,← sq,← Complex.ofReal_pow,Real.sq_sqrt hw]
  · rw [mul_zero]

def carga (D : Fin s → Fin s → ℝ) (i : Fin s) (x : ℝ) := sigma D i * max x 0

theorem cargaNN (D : Fin s → Fin s → ℝ) (i : Fin s) (x : ℝ) : 0 ≤ carga D i x :=
  mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)

/-- Separación de los dos bloques de exponentes del monomio, manteniendo
    la misma etiqueta i para la fase y su conjugada. -/
theorem separa (D : Fin s → Fin s → ℝ) (e : ℤ) (d : Eje s →₀ ℕ) (c : ℂ)
    (x : Fin s → ℝ) :
    lectura D (fases e) (monomial d c) x = fun θ : Toro s =>
      c * ∏ i, angular e (carga D i (x i)) (d (Sum.inl i)) (d (Sum.inr i)) (θ i) := by
  funext θ
  rw [lectura,eval_monomial,Finsupp.prod_pow,Fintype.prod_sum_type,← prod_mul_distrib]
  rfl

theorem lecturaIntegrable (D : Fin s → Fin s → ℝ) (e : ℤ) (d : Eje s →₀ ℕ)
    (c : ℂ) (x : Fin s → ℝ) : Integrable (lectura D (fases e) (monomial d c) x) := by
  rw [separa]
  exact (Integrable.fintype_prod (f:=fun i =>
    angular e (carga D i (x i)) (d (Sum.inl i)) (d (Sum.inr i)))
    (fun i => angularIntegrable _ _ _ _)).const_mul c

theorem angularCompleta (D : Fin s → Fin s → ℝ) (he : e ≠ 0) (d : Eje s →₀ ℕ)
    (c : ℂ) (x : Fin s → ℝ) :
    (∫ θ : Toro s, lectura D (fases e) (monomial d c) x θ) =
      c * ∏ i, paridad (carga D i (x i)) (d (Sum.inl i)) (d (Sum.inr i)) := by
  rw [separa,integral_const_mul,integral_fintype_prod_eq_prod (Fin s) (E:=fun _ => Angulo)
    (fun i => angular e (carga D i (x i)) (d (Sum.inl i)) (d (Sum.inr i)))]
  exact congrArg (fun z : ℂ => c*z) (prod_congr rfl fun i _ => promedio he (cargaNN D i _) _ _)

end
end ReinasFirmada.Fases
