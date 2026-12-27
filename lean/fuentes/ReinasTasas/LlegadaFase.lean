import ReinasTasas.Llegada
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

namespace ReinasTasas
open Filter Topology Finset ReinasTrayecto ReinasMascara
open MeasureTheory
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

attribute [local instance] Real.fact_zero_lt_one
abbrev UnitAddTorus (ι : Type) := ι → UnitAddCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [UnitAddCircle]⟩

/-- Carácter entero en el círculo de longitud uno, con medida de masa uno. -/
def faseEntera (k : ℤ) (x : UnitAddCircle) : ℂ := AddCircle.toCircle (k • x)

theorem fourier_coe_apply (k : ℤ) (x : ℝ) : faseEntera k (x : UnitAddCircle) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k * x) := by
  unfold faseEntera
  rw [← QuotientAddGroup.mk_zsmul,AddCircle.toCircle_apply_mk,Circle.coe_exp,zsmul_eq_mul]
  push_cast
  congr 1
  ring

theorem integralFaseEntera (k : ℤ) (hk : k ≠ 0) :
    (∫ x : UnitAddCircle, faseEntera k x) = 0 := by
  let s : ℝ := 1 / (2 * (k:ℝ))
  have he : faseEntera k (s : UnitAddCircle) = -1 := by
    rw [fourier_coe_apply]
    have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    have hh : (2:ℂ) * Real.pi * Complex.I * k * s = Real.pi * Complex.I := by
      unfold s
      push_cast
      field_simp
      ring
    rw [hh,Complex.exp_pi_mul_I]
  apply integral_eq_zero_of_add_right_eq_neg (g := (s : UnitAddCircle))
  intro x
  change faseEntera k (x + (s : UnitAddCircle)) = -faseEntera k x
  rw [faseEntera,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  change faseEntera k x * faseEntera k (s : UnitAddCircle) = _
  rw [he,mul_neg_one]

variable {d : Type} [Fintype d]

def mFourier (b : d → ℤ) : C(UnitAddTorus d, ℂ) where
  toFun x := ∏ i, faseEntera (b i) (x i)
  continuous_toFun := by
    apply continuous_finset_prod
    intro i _
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((continuous_zsmul (b i)).comp (continuous_apply i)))

theorem mFourier_add {b c : d → ℤ} {x : UnitAddTorus d} :
    mFourier (b + c) x = mFourier b x * mFourier c x := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,faseEntera,add_smul,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem mFourier_zero : mFourier (0 : d → ℤ) = 1 := by
  ext x
  simp [mFourier,faseEntera]

theorem mFourier_unit (b : d → ℤ) (x : UnitAddTorus d) : ‖mFourier b x‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,faseEntera,norm_prod,Circle.norm_coe,prod_const_one]

theorem ortogonalUnos (b : d → ℤ) :
    (∫ x : UnitAddTorus d, mFourier b x * mFourier (-1) x) = if b = 1 then 1 else 0 := by
  simp_rw [← mFourier_add]
  split_ifs with h
  · rw [h,add_neg_cancel,mFourier_zero]
    simp
  have hne : b + -1 ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  simp only [mFourier,ContinuousMap.coe_mk]
  rw [integral_fintype_prod_eq_prod d (E:=fun _ => UnitAddCircle)
    (fun i => faseEntera ((b + -1) i))]
  exact prod_eq_zero (mem_univ j) (integralFaseEntera _ hj)

theorem faseMultiple (u : d → ℤ) (x : UnitAddTorus d) (k : ℕ) :
    mFourier (k • u) x = mFourier u x ^ k := by
  induction k with
  | zero => simp [mFourier_zero]
  | succ k ih => rw [succ_nsmul,mFourier_add,ih,pow_succ]

/-- Se puede integrar la serie exponencial de un átomo multiplicada por
cualquier función continua en el toro finito. -/
theorem serieFase (A : UnitAddTorus d → ℂ) (hA : Continuous A) (b u : d → ℤ) (p : ℂ) :
    HasSum (fun k : ℕ => p^k / k.factorial *
        (∫ x : UnitAddTorus d, mFourier (b + k • u) x * A x))
      (∫ x : UnitAddTorus d, mFourier b x * (Complex.exp (p * mFourier u x) * A x)) := by
  let B : C(UnitAddTorus d, ℂ) := ⟨A,hA⟩
  let F : ℕ → UnitAddTorus d → ℂ := fun k x =>
    p^k / k.factorial * (mFourier (b + k • u) x * A x)
  let W : ℕ → UnitAddTorus d → ℝ := fun k _ => ‖p‖^k / k.factorial * ‖B‖
  have hm (k : ℕ) : AEStronglyMeasurable (F k) volume :=
    (continuous_const.mul ((mFourier _).continuous.mul hA)).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ x ∂volume, ‖F k x‖ ≤ W k x := by
    apply Eventually.of_forall
    intro x
    simp only [F,W,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mFourier_unit,one_mul]
    exact B.norm_coe_le_norm x
  have hs : ∀ᵐ x ∂volume, Summable fun k => W k x :=
    Eventually.of_forall fun _ => (Real.summable_pow_div_factorial ‖p‖).mul_right ‖B‖
  have hi : Integrable (fun x => ∑' k, W k x) volume :=
    integrable_const (∑' k : ℕ, ‖p‖^k / k.factorial * ‖B‖)
  have hl : ∀ᵐ x ∂volume, HasSum (fun k => F k x)
      (mFourier b x * (Complex.exp (p * mFourier u x) * A x)) := by
    apply Eventually.of_forall
    intro x
    rw [Complex.exp_eq_exp_ℂ]
    apply HasSum.congr_fun (((NormedSpace.expSeries_div_hasSum_exp ℂ
      (p * mFourier u x)).mul_right (A x)).mul_left (mFourier b x))
    intro k
    simp only [F,mFourier_add,faseMultiple,mul_pow,div_eq_mul_inv]
    ring
  simpa only [F,integral_const_mul] using
    hasSum_integral_of_dominated_convergence W hm hb hs hi hl

variable {n : ℕ} {L : Finset ℕ}

/-- Incidencia del átomo como frecuencia entera en el toro de las líneas vivas. -/
def frecuenciaAtomo (n : ℕ) (L : Finset ℕ) (a : Ind n L) (j : Fin L.card) : ℤ :=
  if j ∈ inc n L a then 1 else 0

theorem frecuenciaPos (a : Ind n L) : 0 ≤ frecuenciaAtomo n L a := by
  intro j
  unfold frecuenciaAtomo
  split_ifs <;> norm_num

theorem frecuenciaOcupada (a : Ind n L) : ∃ j, frecuenciaAtomo n L a j = 1 := by
  have hp : 0 < (inc n L a).card := by
    rcases ReinasFila.Fisico.fq_tipo n L a with ⟨h,_⟩|⟨h,_⟩ <;> omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  exact ⟨j,if_pos hj⟩

theorem fueraDeMargen (a : Ind n L) (b : Fin L.card → ℤ) (hb : 0 ≤ b)
    (X : Finset (Ind n L)) {k : ℕ} (hk : 2 ≤ k) :
    b + k • frecuenciaAtomo n L a + ∑ e ∈ X, frecuenciaAtomo n L e ≠ 1 := by
  intro h
  obtain ⟨j,hj⟩ := frecuenciaOcupada a
  have hj' := congrFun h j
  have hpos : 0 ≤ ∑ e ∈ X, frecuenciaAtomo n L e j :=
    sum_nonneg fun e _ => frecuenciaPos e j
  have hb' : 0 ≤ b j := hb j
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,Pi.one_apply,hj] at hj'
  rw [nsmul_eq_mul,mul_one] at hj'
  omega

/-- Extracción conjunta del coeficiente de márgenes uno, manteniendo
una frecuencia previa no negativa. Cada término de grado al menos dos
en un átomo tiene integral nula por alguna de las líneas que ocupa. -/
theorem extraeUnos (p : Ind n L → ℂ) (S : Finset (Ind n L))
    (b : Fin L.card → ℤ) (hb : 0 ≤ b) :
    (∫ x : UnitAddTorus (Fin L.card), mFourier b x * (mFourier (-1) x *
      ∏ e ∈ S, Complex.exp (p e * mFourier (frecuenciaAtomo n L e) x))) =
    ∑ X ∈ S.powerset, if b + ∑ e ∈ X, frecuenciaAtomo n L e = 1 then
      ∏ e ∈ X, p e else 0 := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    simpa only [prod_empty,mul_one,powerset_empty,sum_singleton,sum_empty,add_zero] using
      ortogonalUnos b
  | @insert a S ha ih =>
    let u := frecuenciaAtomo n L
    let A : UnitAddTorus (Fin L.card) → ℂ := fun x =>
      mFourier (-1) x * ∏ e ∈ S, Complex.exp (p e * mFourier (u e) x)
    have hA : Continuous A :=
      (mFourier _).continuous.mul (continuous_finset_prod S fun e _ =>
        Complex.continuous_exp.comp (continuous_const.mul (mFourier (u e)).continuous))
    let Z (c : Fin L.card → ℤ) : ℂ :=
      ∑ X ∈ S.powerset, if c + ∑ e ∈ X, u e = 1 then ∏ e ∈ X, p e else 0
    let f (k : ℕ) := (p a)^k / k.factorial * Z (b + k • u a)
    have hma (k : ℕ) : 0 ≤ b + k • u a := by
      intro j
      change (0:ℤ) ≤ b j + k • u a j
      rw [nsmul_eq_mul]
      exact add_nonneg (hb j) (mul_nonneg (by positivity) (frecuenciaPos a j))
    have hs : HasSum f (∫ x, mFourier b x * (Complex.exp (p a * mFourier (u a) x) * A x)) := by
      apply HasSum.congr_fun (serieFase A hA b (u a) (p a))
      intro k
      exact congrArg (fun v => (p a)^k / k.factorial * v) (ih (b + k • u a) (hma k)).symm
    have htr : HasSum f (∑ k ∈ range 2, f k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have hk' : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (mem_range.mpr h))
      have hz : Z (b + k • u a) = 0 := by
        apply sum_eq_zero
        intro X _
        exact if_neg (fueraDeMargen a b hb X hk')
      simp only [f,hz,mul_zero]
    have e : (∫ x, mFourier b x * (Complex.exp (p a * mFourier (u a) x) * A x)) =
        Z b + p a * Z (b + u a) := by
      simpa [f,sum_range_succ] using hs.unique htr
    rw [sum_powerset_insert ha]
    refine Eq.trans ?_ (e.trans ?_)
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only [A,u]
      rw [prod_insert ha]
      ring
    · refine congrArg (Z b + ·) ?_
      rw [show Z (b+u a) = ∑ X ∈ S.powerset, if b + u a + ∑ e ∈ X, u e = 1 then
        ∏ e ∈ X, p e else 0 from rfl,mul_sum]
      apply sum_congr rfl
      intro X hX
      have hn : a ∉ X := fun h => ha (mem_powerset.mp hX h)
      rw [sum_insert hn,prod_insert hn,← add_assoc,mul_ite,mul_zero]

theorem cubiertasFrecuencia (X : Finset (Ind n L)) :
    X ∈ cubiertas n L ↔ ∑ a ∈ X, frecuenciaAtomo n L a = 1 := by
  simp only [cubiertas,mem_filter,mem_univ,true_and,funext_iff,Finset.sum_apply,
    frecuenciaAtomo,Pi.one_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_eq_one]

/-- La función característica de los márgenes de Poisson independientes,
con el centrado de una unidad por línea. -/
def integralUnos (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) : ℂ :=
  ∫ x : UnitAddTorus (Fin L.card), mFourier (-1) x * Complex.exp
    (∑ a, (p a : ℂ) * (mFourier (frecuenciaAtomo n L a) x - 1))

theorem integralUnos_eq (p : Ind n L → ℝ) :
    integralUnos n L p = (masaUnos n L p : ℂ) := by
  let c := Complex.exp (-(∑ a, (p a : ℂ)))
  have he (x : UnitAddTorus (Fin L.card)) :
      mFourier (-1) x * Complex.exp (∑ a, (p a : ℂ) * (mFourier (frecuenciaAtomo n L a) x - 1)) =
        c * (mFourier (0 : Fin L.card → ℤ) x * (mFourier (-1) x *
          ∏ a, Complex.exp ((p a : ℂ) * mFourier (frecuenciaAtomo n L a) x))) := by
    simp only [mul_sub,mul_one,sum_sub_distrib]
    rw [sub_eq_add_neg,Complex.exp_add]
    simp only [Complex.exp_sum,
      mFourier_zero,ContinuousMap.one_apply,one_mul,c]
    ring
  unfold integralUnos
  simp_rw [he]
  rw [integral_const_mul,extraeUnos (fun a => (p a : ℂ)) univ 0 le_rfl]
  have h : cubiertas n L = (univ : Finset (Ind n L)).powerset.filter
      (fun X => (0 : Fin L.card → ℤ) + ∑ a ∈ X, frecuenciaAtomo n L a = 1) := by
    ext X
    simp [cubiertasFrecuencia,mem_powerset]
  rw [masaUnos,h,sum_filter]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_zero,apply_ite (Complex.ofReal),mul_sum,c]
  apply sum_congr rfl
  intro X _
  rw [mul_ite,mul_zero]

/-- El exponente centrado en coordenadas reales del toro. -/
def anguloAtomo (n : ℕ) (L : Finset ℕ) (v : Fin L.card → ℝ) (a : Ind n L) : ℂ :=
  2 * Real.pi * Complex.I * ReinasMascara.lectura (inc n L) v a

def exponenteUnos (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (v : Fin L.card → ℝ) : ℂ :=
  ∑ a, (p a : ℂ) * (Complex.exp (anguloAtomo n L v a) - 1 - anguloAtomo n L v a)

theorem faseAtomo (v : Fin L.card → ℝ) (a : Ind n L) :
    mFourier (frecuenciaAtomo n L a) (fun j => (v j : UnitAddCircle)) =
      Complex.exp (anguloAtomo n L v a) := by
  have hsum : (∑ j, 2 * (Real.pi : ℂ) * Complex.I *
      (frecuenciaAtomo n L a j : ℂ) * (v j : ℂ)) = anguloAtomo n L v a := by
    rw [anguloAtomo,ReinasMascara.lectura,Complex.ofReal_sum,mul_sum]
    conv_rhs => rw [← show univ.filter (fun j => j ∈ inc n L a) = inc n L a by simp,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ inc n L a <;> simp [frecuenciaAtomo,h]
  simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one,
    ← Complex.exp_sum,hsum]

/-- Los márgenes físicos cancelan simultáneamente los términos lineales.
La identidad vale en todo el toro y para cualquier representante. -/
theorem centraFase {p : Ind n L → ℝ} (hp : ReinasFila.Fisico.EsPunto n L 0 p)
    (v : Fin L.card → ℝ) :
    mFourier (-1) (fun j => (v j : UnitAddCircle)) *
      Complex.exp (∑ a, (p a : ℂ) * (mFourier (frecuenciaAtomo n L a)
        (fun j => (v j : UnitAddCircle)) - 1)) = Complex.exp (exponenteUnos n L p v) := by
  have hpar := parMargen (a:=inc n L) (I:=univ) (J:=univ) (fun _ _ => subset_univ _) p v
  have hmar (j) : ReinasMascara.margen (inc n L) univ p j = 1 := hp.eq j (mem_univ j)
  simp only [hmar,one_mul] at hpar
  have hc : (∑ a, (p a : ℂ) * anguloAtomo n L v a) =
      2 * (Real.pi : ℂ) * Complex.I * (∑ j, (v j : ℂ)) := by
    rw [← Complex.ofReal_sum,← hpar,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Complex.ofReal_mul,anguloAtomo]
    ring
  have hm : mFourier (-1) (fun j => (v j : UnitAddCircle)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (∑ j, (v j : ℂ)))) := by
    simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,
      div_one,Pi.neg_apply,Pi.one_apply,Int.cast_neg,Int.cast_one,← Complex.exp_sum]
    rw [mul_sum,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hm,faseAtomo,← Complex.exp_add]
  unfold exponenteUnos
  rw [sum_congr rfl (fun a _ => mul_sub (p a : ℂ)
    (Complex.exp (anguloAtomo n L v a) - 1) (anguloAtomo n L v a)),sum_sub_distrib,hc]
  rw [sub_eq_neg_add]

/-- Resto absoluto a cualquier orden finito en el exponente centrado.
El error se suma con los pesos físicos antes de integrar. -/
theorem restoExponente {p : Ind n L → ℝ} (hp : ReinasFila.Fisico.EsPunto n L 0 p)
    (v : Fin L.card → ℝ) (k : ℕ) :
    ‖exponenteUnos n L p v - ∑ a, (p a : ℂ) *
      ((∑ m ∈ range k, (anguloAtomo n L v a)^m / m.factorial) - 1 - anguloAtomo n L v a)‖ ≤
    ∑ a, p a * (‖anguloAtomo n L v a‖^k * Real.exp ‖anguloAtomo n L v a‖) := by
  rw [exponenteUnos,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro a _
  rw [← mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp.pos a)]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _) (hp.pos a).le

/-- La suma de cuadrados de las frecuencias usa exactamente la forma
de la matriz del determinante físico en el complemento del vector polar. -/
theorem frecuenciaCuadratica (p : Ind n L → ℝ) (v : Fin L.card → ℝ) :
    ∑ a, p a * ‖anguloAtomo n L v a‖^2 =
      (2 * Real.pi)^2 * energia (inc n L) univ p v := by
  rw [energia,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [anguloAtomo,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  norm_num
  ring

theorem frecuenciaW (p : Ind n L → ℝ) (v : Fin L.card → ℝ)
    (h : ∑ i, polar n L i * v i = 0) :
    ∑ a, p a * ‖anguloAtomo n L v a‖^2 =
      (2 * Real.pi)^2 * ∑ i, (∑ j, corregida (inc n L) p (polar n L) i j * v j) * v i := by
  rw [frecuenciaCuadratica]
  unfold corregida
  rw [rayleigh,h]
  simp

theorem anguloCuadrado (v : Fin L.card → ℝ) (a : Ind n L) :
    (anguloAtomo n L v a)^2 = -((‖anguloAtomo n L v a‖^2 : ℝ) : ℂ) := by
  simp only [anguloAtomo,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,Complex.I_sq]
  norm_num

/-- Control local en la escala del Gram. La condición sobre los ángulos
se refiere a los átomos uno por uno. -/
theorem restoCuadratico {p : Ind n L → ℝ} (hp : ReinasFila.Fisico.EsPunto n L 0 p)
    (v : Fin L.card → ℝ) (h : ∀ a, ‖anguloAtomo n L v a‖ ≤ 1 / 8) :
    ‖exponenteUnos n L p v + ((∑ a, p a * ‖anguloAtomo n L v a‖^2 : ℝ) : ℂ) / 2‖ ≤
      (∑ a, p a * ‖anguloAtomo n L v a‖^2) / 4 := by
  have h3 := restoExponente hp v 3
  have ht (a : Ind n L) : (∑ m ∈ range 3, (anguloAtomo n L v a)^m / m.factorial) -
      1 - anguloAtomo n L v a = -((‖anguloAtomo n L v a‖^2 : ℝ) : ℂ) / 2 := by
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,anguloCuadrado]
    norm_num [Nat.factorial]
    ring
  simp_rw [ht] at h3
  simp only [neg_div,mul_neg,← mul_div_assoc,sum_neg_distrib,← sum_div,sub_neg_eq_add] at h3
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  apply h3.trans
  rw [sum_div]
  apply sum_le_sum
  intro a _
  let x := ‖anguloAtomo n L v a‖
  have h0 : 0 ≤ x := norm_nonneg _
  have hx : x ≤ 1/8 := h a
  have he : Real.exp x ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-x)).mpr (by linarith))
  have hx' : x * Real.exp x ≤ 1/4 :=
    (mul_le_mul hx he (Real.exp_pos x).le (by norm_num)).trans (by norm_num)
  calc
    _ = p a * x^2 * (x * Real.exp x) := by change p a * (x^3 * Real.exp x) = _; ring
    _ ≤ p a * x^2 * (1/4) := mul_le_mul_of_nonneg_left hx' (mul_nonneg (hp.pos a).le (sq_nonneg _))
    _ = _ := by dsimp only [x]; ring

theorem decaeFase {p : Ind n L → ℝ} (hp : ReinasFila.Fisico.EsPunto n L 0 p)
    {γ : ℝ} (hg : brecha (inc n L) univ univ p (polar n L) γ)
    (v : Fin L.card → ℝ) (hv : ∑ i, polar n L i * v i = 0)
    (h : ∀ a, ‖anguloAtomo n L v a‖ ≤ 1 / 8) :
    ‖Complex.exp (exponenteUnos n L p v)‖ ≤
      Real.exp (-(Real.pi^2 * γ * ∑ i, v i ^ 2)) := by
  have hf := (Complex.re_le_norm _).trans (restoCuadratico hp v h)
  rw [frecuenciaCuadratica] at hf
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re] at hf
  have hgap := hg v ⟨fun i hi => (hi (mem_univ _)).elim,hv⟩
  rw [Complex.norm_exp,Real.exp_le_exp]
  linarith only [hf,mul_le_mul_of_nonneg_left hgap (sq_nonneg Real.pi)]

end
end ReinasTasas
