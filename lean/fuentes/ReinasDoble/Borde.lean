import ReinasMetas.HojasDisco
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ReinasDoble.Borde
open Finset MeasureTheory ReinasComponentes.Llegada ReinasDiscos.Ancla
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {R C ρ : ℝ}

/-- Valores singulares no negativos. El peso radial x es el módulo
    al cuadrado de una gaussiana circular de varianza uno. -/
def sigma (D : Fin s → Fin s → ℝ) (i : Fin s) := Real.sqrt (modo D i)
def energia (D : Fin s → Fin s → ℝ) (x : Fin s → ℝ) :=
  ∑ i, sigma D i * max (x i) 0

def eje (a : ℝ) : ℝ → ℝ :=
  (Set.Ioi (0:ℝ)).indicator (fun x => Real.exp ((a-1)*x))

def radial (x : Fin s → ℝ) := ∏ i, eje 0 (x i)
def coste (C ρ R : ℝ) := R*C/(1-R*ρ)

theorem energiaNN (D : Fin s → Fin s → ℝ) (x : Fin s → ℝ) : 0 ≤ energia D x :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)

theorem radialNN (x : Fin s → ℝ) : 0 ≤ radial x := by
  refine prod_nonneg fun i _ => ?_
  unfold eje Set.indicator
  split <;> positivity

theorem ejeMeas (a : ℝ) : Measurable (eje a) := by
  unfold eje
  exact (by fun_prop : Measurable (fun x : ℝ => Real.exp ((a-1)*x))).indicator measurableSet_Ioi

theorem laplaceEje {a : ℝ} (ha : a < 1) :
    Integrable (eje a) ∧ (∫ t, eje a t) = (1-a)⁻¹ := by
  have h : a-1 < 0 := sub_neg.mpr ha
  constructor
  · exact (integrableOn_exp_mul_Ioi h 0).integrable_indicator measurableSet_Ioi
  · rw [eje,integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi h,mul_zero,Real.exp_zero,
      show a-1 = -(1-a) by ring,neg_div_neg_eq,one_div]

theorem ejeInclinado (a x : ℝ) : eje 0 x * Real.exp (a * max x 0) = eje a x := by
  by_cases hx : x ∈ Set.Ioi (0:ℝ)
  · rw [eje,eje,Set.indicator_of_mem hx,Set.indicator_of_mem hx,
      max_eq_left (le_of_lt (show 0 < x from hx)),← Real.exp_add]
    congr 1
    ring
  · simp only [eje,Set.indicator,if_neg hx,zero_mul]

theorem radialInclinado (D : Fin s → Fin s → ℝ) (R : ℝ) :
    (fun x => radial x * Real.exp (R * energia D x)) =
      fun x => ∏ i, eje (R * sigma D i) (x i) := by
  funext x
  rw [radial,energia,mul_sum,Real.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← mul_assoc,ejeInclinado]

theorem sigmaLe (h : Clase D C ρ) (i : Fin s) : sigma D i ≤ ρ :=
  Real.sqrt_le_iff.mpr ⟨(norm_nonneg _).trans h.operador,modoLe h i⟩

theorem sumaSigma (h : Clase D C ρ) : ∑ i, sigma D i ≤ C * Real.sqrt s := by
  have hC : 0 ≤ C := zero_le_one.trans h.uno
  have ht (i : Fin s) : sigma D i ^ 2 = modo D i := Real.sq_sqrt (modoNoNeg D i)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (sigma D) (fun _ => (1:ℝ))
  simp only [mul_one,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcs
  have hh : (∑ i, sigma D i)^2 ≤ (C * Real.sqrt s)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul_of_nonneg_right (totalModos h) (by positivity))
  exact le_of_sq_le_sq hh (by positivity)

theorem laplace (h : Clase D C ρ) (hr : 0 ≤ R) (hg : R*ρ < 1) :
    Integrable (fun x => radial x * Real.exp (R * energia D x)) ∧
    (∫ x, radial x * Real.exp (R * energia D x)) ≤ Real.exp (coste C ρ R * Real.sqrt s) := by
  have hx (i : Fin s) : R * sigma D i ≤ R * ρ := mul_le_mul_of_nonneg_left (sigmaLe h i) hr
  have hl (i : Fin s) := laplaceEje ((hx i).trans_lt hg)
  rw [radialInclinado]
  constructor
  · exact Integrable.fintype_prod (f:=fun i => eje (R*sigma D i)) (fun i => (hl i).1)
  · rw [integral_fintype_prod_eq_prod (Fin s) (E:=fun _ => ℝ)
      (fun i => eje (R * sigma D i))]
    calc
      _ ≤ ∏ i, Real.exp (R*sigma D i / (1-R*ρ)) := by
        refine prod_le_prod ?_ ?_
        · intro i _
          rw [(hl i).2]
          exact inv_nonneg.mpr (sub_nonneg.mpr ((hx i).trans hg.le))
        · intro i _
          rw [(hl i).2]
          have h0 : 0 < 1 - R * ρ := sub_pos.mpr hg
          have h1 : 0 < 1 - R * sigma D i := sub_pos.mpr ((hx i).trans_lt hg)
          have h2 : 0 ≤ R * sigma D i := mul_nonneg hr (Real.sqrt_nonneg _)
          have hu := div_le_div_of_nonneg_left h2 h0 (sub_le_sub_left (hx i) 1)
          refine le_trans ?_ (Real.add_one_le_exp (R*sigma D i/(1-R*ρ)))
          refine le_trans ?_ (add_le_add_right hu 1)
          rw [← one_div]
          exact le_of_eq (by field_simp <;> ring)
      _ ≤ _ := by
        rw [← Real.exp_sum,← sum_div,← mul_sum]
        apply Real.exp_le_exp.mpr
        refine le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sumaSigma h) hr) (sub_nonneg.mpr hg.le)) ?_
        exact le_of_eq (by unfold coste; ring)

/-- La cancelación de la suma lineal deja sólo energía cuadrática. -/
theorem productoCentrado (hs : 0 < s) (a : Fin s → ℂ) (ha : ∑ i, a i = 0) :
    ‖∏ i, (1 + a i)‖ ^ 2 ≤ (1 + (∑ i, ‖a i‖^2) / (s:ℝ)) ^ s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hi (i : Fin s) : ‖1 + a i‖^2 = 1 + ‖a i‖^2 + 2 * (a i).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,Complex.sq_norm,
      one_mul,Complex.conj_re]
  have ht : (∑ i, ‖1 + a i‖^2) = (s:ℝ) + ∑ i, ‖a i‖^2 := by
    simp only [hi,sum_add_distrib,← mul_sum,← Complex.re_sum,ha,Complex.zero_re,mul_zero,
      add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ham := Real.geom_mean_le_arith_mean univ (fun _ : Fin s => (1:ℝ))
    (fun i => ‖1 + a i‖^2) (fun _ _ => zero_le_one)
    (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hs')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,ht,add_div,div_self hs'.ne'] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun _ _ => sq_nonneg _) _)
    ham s
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun _ _ => sq_nonneg _) hs.ne'] at hpow
  rw [norm_prod,← prod_pow]
  exact hpow

theorem dosFamilias (hs : 0 < s) (a b : Fin s → ℂ) {W : ℝ}
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hea : ∑ i, ‖a i‖^2 = W) (heb : ∑ i, ‖b i‖^2 = W) :
    ‖(∏ i, (1 + a i)) * ∏ i, (1 + b i)‖ ≤ (1 + W / (s:ℝ)) ^ s := by
  have h1 := productoCentrado hs a ha
  have h2 := productoCentrado hs b hb
  rw [hea] at h1
  rw [heb] at h2
  rw [norm_mul]
  nlinarith only [h1,h2,sq_nonneg (‖∏ i, (1 + a i)‖ - ‖∏ i, (1 + b i)‖)]

end
end ReinasDoble.Borde
