import ReinasDoble.Borde
import Mathlib.Data.Nat.Choose.Cast

namespace ReinasDoble.Borde
open Finset MeasureTheory Filter ReinasComponentes.Llegada ReinasDiscos.Ancla
open ReinasRecorte (logUnif)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {R C ρ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- La parte angular se deja en cualquier espacio de probabilidad. Las
    variables radiales tienen densidad explícita en todo el ortante. -/
def fase (μ : Measure Ω) (a b : (Fin s → ℝ) → Ω → Fin s → ℂ)
    (v : ℂ) (x : Fin s → ℝ) : ℂ :=
  ∫ θ, (∏ i, (1 + v * a x θ i)) * (∏ i, (1 + v * b x θ i)) ∂μ

structure Campos (D : Fin s → Fin s → ℝ) (μ : Measure Ω) where
  a : (Fin s → ℝ) → Ω → Fin s → ℂ
  b : (Fin s → ℝ) → Ω → Fin s → ℂ
  sumaA : ∀ x θ, ∑ i, a x θ i = 0
  sumaB : ∀ x θ, ∑ i, b x θ i = 0
  normaA : ∀ x θ, ∑ i, ‖a x θ i‖^2 = energia D x
  normaB : ∀ x θ, ∑ i, ‖b x θ i‖^2 = energia D x
  wick : ∀ v, parcialesZ D (v^2) = ∫ x, (radial x:ℂ) * fase μ a b v x

theorem faseLe (h : Campos D μ) (hs : 0 < s) (v : ℂ) (x : Fin s → ℝ) :
    ‖fase μ h.a h.b v x‖ ≤ (1 + ‖v^2‖*energia D x/(s:ℝ)) ^ s := by
  let M := (1 + ‖v^2‖*energia D x/(s:ℝ)) ^ s
  have he : (∫ _θ : Ω, M ∂μ) = M := by simp
  unfold fase
  refine le_trans (norm_integral_le_of_norm_le (μ:=μ) (integrable_const M) ?_) he.le
  refine Eventually.of_forall fun θ => ?_
  refine dosFamilias hs (fun i => v * h.a x θ i) (fun i => v * h.b x θ i)
    (W:=‖v^2‖*energia D x) ?_ ?_ ?_ ?_
  · rw [← mul_sum,h.sumaA,mul_zero]
  · rw [← mul_sum,h.sumaB,mul_zero]
  · simp only [norm_mul,mul_pow,← mul_sum,h.normaA,norm_pow]
  · simp only [norm_mul,mul_pow,← mul_sum,h.normaB,norm_pow]

/-- La integración contra Gamma se convierte en una suma finita de
    densidades normalizadas. No se intercambian dos integrales impropias. -/
theorem binomio (s : ℕ) {t : ℝ} (ht : 0 < t) (w : ℝ) :
    densidad s t * (1+w/t)^s =
      ∑ j ∈ range (s+1), densidad (s-j) t * (w^j / (j.factorial:ℝ)) := by
  have he : densidad s t * (1+w/t)^s = (Real.exp (-t) / s.factorial) * (w+t)^s := by
    rw [densidad,show 1+w/t = (w+t)/t by field_simp; ring,div_pow]
    field_simp
    ring
  rw [he,add_pow,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjs : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_choose ℝ hjs,densidad]
  field_simp
  ring

def termino (D : Fin s → Fin s → ℝ) (R : ℝ) (j : ℕ) (x : Fin s → ℝ) :=
  radial x * ((R*energia D x)^j / (j.factorial:ℝ))

theorem terminoNN (D : Fin s → Fin s → ℝ) (hr : 0 ≤ R) (j : ℕ) (x : Fin s → ℝ) :
    0 ≤ termino D R j x :=
  mul_nonneg (radialNN x) (div_nonneg (pow_nonneg (mul_nonneg hr (energiaNN D x)) j)
    (Nat.cast_nonneg _))

theorem sumaTerminos (D : Fin s → Fin s → ℝ) (hr : 0 ≤ R) (N : ℕ) (x : Fin s → ℝ) :
    ∑ j ∈ range N, termino D R j x ≤ radial x * Real.exp (R*energia D x) := by
  unfold termino
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hr (energiaNN D x)) N)
    (radialNN x)

theorem terminoIntegrable (h : Clase D C ρ) (hr : 0 ≤ R) (hg : R*ρ < 1) (j : ℕ) :
    Integrable (termino D R j) := by
  have hm : Measurable (radial (s:=s)) := by
    unfold radial
    exact Finset.measurable_prod _ (fun i _ => (ejeMeas 0).comp (measurable_pi_apply i))
  have he : Measurable (energia D) := by
    unfold energia
    fun_prop
  have ht : Measurable (termino D R j) := by
    unfold termino
    fun_prop
  refine (laplace h hr hg).1.mono' ht.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (terminoNN D hr j x)]
  exact (single_le_sum (f:=fun k => termino D R k x) (fun k _ => terminoNN D hr k x)
    (mem_range.mpr (Nat.lt_succ_self j))).trans (sumaTerminos D hr (j+1) x)

def peso (D : Fin s → Fin s → ℝ) (R : ℝ) (j : ℕ) := ∫ x, termino D R j x

theorem masaPesos (h : Clase D C ρ) (hr : 0 ≤ R) (hg : R*ρ < 1) :
    ∑ j ∈ range (s+1), peso D R j ≤ Real.exp (coste C ρ R * Real.sqrt s) := by
  have hu := terminoIntegrable h hr hg
  unfold peso
  rw [← integral_finset_sum (range (s+1)) (f:=termino D R) (fun j _ => hu j)]
  exact (integral_mono (integrable_finset_sum _ (f:=termino D R) (fun j _ => hu j)) (laplace h hr hg).1
    (sumaTerminos D hr (s+1))).trans (laplace h hr hg).2

theorem dominaPunto (h : Clase D C ρ) (hr : 0 ≤ R) (hg : R*ρ < 1)
    (f : Campos D μ) {z : ℂ} (hz : ‖z‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    ‖integrando D z t‖ ≤ ∑ j ∈ range (s+1), densidad (s-j) t * peso D R j := by
  let y := Complex.ofReal ((s:ℝ)/t)*z
  let v := y ^ (((2:ℕ):ℂ)⁻¹)
  have hv : v^2 = y := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hw := f.wick v
  rw [hv] at hw
  let g (j : ℕ) (x : Fin s → ℝ) := densidad (s-j) t * termino D R j x
  have hi (j : ℕ) : Integrable (g j) :=
    (terminoIntegrable h hr hg j).const_mul _
  have hI : (∫ x, ∑ j ∈ range (s+1), g j x) =
      ∑ j ∈ range (s+1), densidad (s-j) t * peso D R j := by
    rw [integral_finset_sum _ (f:=g) (fun j _ => hi j)]
    exact sum_congr rfl fun j _ => by unfold g peso; rw [integral_const_mul]
  have hd : 0 ≤ densidad s t := by unfold densidad; positivity
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.tam
  rw [← hI,normaIntegrando D z ht]
  change densidad s t * ‖parcialesZ D y‖ ≤ _
  rw [hw,← abs_of_nonneg hd,← Real.norm_eq_abs,
    ← Complex.norm_real,← norm_mul,← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_finset_sum (range (s+1)) (f:=g) (fun j _ => hi j))
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg (radialNN x)]
  have hx := energiaNN D x
  have hm : ‖v^2‖*energia D x/(s:ℝ) ≤ R*energia D x/t := by
    rw [hv,show y = Complex.ofReal ((s:ℝ)/t)*z from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (div_pos hs ht)]
    calc
      _ = ‖z‖*energia D x/t := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz hx) ht.le
  calc
    _ ≤ densidad s t * (radial x * (1+R*energia D x/t)^s) := by
      apply mul_le_mul_of_nonneg_left _ hd
      apply mul_le_mul_of_nonneg_left _ (radialNN x)
      exact (faseLe f h.tam v x).trans (pow_le_pow_left₀ (by positivity)
        (add_le_add_left hm 1) s)
    _ = _ := by
      rw [← mul_assoc,mul_comm (densidad s t),mul_assoc,binomio s ht,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold g termino
      ring

/-- Cota de la integral absoluta en el radio grande. El único dato
    gaussiano es la representación de los campos, sin hipótesis de cola
    ni de crecimiento y sin constante adicional. -/
theorem crecimientoGamma (h : Clase D C ρ) (hr : 0 ≤ R) (hg : R*ρ < 1)
    (f : Campos D μ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    (∫ t : ℝ in Set.Ioi 0, ‖integrando D z t‖) ≤ Real.exp (coste C ρ R * Real.sqrt s) := by
  let g (j : ℕ) (t : ℝ) := densidad (s-j) t * peso D R j
  have hi (j : ℕ) : IntegrableOn (g j) (Set.Ioi 0) :=
    Integrable.mul_const (densidadUno (s-j)).1 _
  have hsum : IntegrableOn (fun t => ∑ j ∈ range (s+1), g j t) (Set.Ioi 0) :=
    integrable_finset_sum _ (f:=g) (fun j _ => hi j)
  refine (setIntegral_mono_on (Integrable.norm (integrableDisco D z)) hsum measurableSet_Ioi
    (fun _ ht => dominaPunto h hr hg f hz ht)).trans ?_
  rw [integral_finset_sum _ (f:=g) (fun j _ => hi j)]
  refine le_trans (le_of_eq ?_) (masaPesos h hr hg)
  refine sum_congr rfl fun j _ => ?_
  rw [show g j = (fun t => densidad (s-j) t * peso D R j) from rfl,
    integral_mul_const,(densidadUno (s-j)).2,one_mul]

open Metric

theorem parcialesDeBorde {M : ℝ} (hR : 0 < R)
    (hm : ∀ y : ℂ, ‖y‖ = R → ‖parcialesZ D y‖ ≤ M) :
    ∀ y : ℂ, ‖y‖ ≤ R → ‖parcialesZ D y‖ ≤ M := by
  have hd : Differentiable ℂ (parcialesZ D) := by
    unfold parcialesZ
    fun_prop
  have hc : DiffContOnCl ℂ (parcialesZ D) (ball 0 R) :=
    hd.differentiableOn.diffContOnCl
  intro y hy
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_ ?_
  · rw [frontier_ball _ hR.ne']
    exact fun z hz => hm z (by simpa only [mem_sphere,dist_zero_right] using hz)
  rwa [closure_ball _ hR.ne',mem_closedBall,dist_zero_right]

/-- Ya no se pide la integral absoluta en el disco mayor. Basta controlar
    en su circunferencia el polinomio de emparejamientos parciales. -/
theorem mayoranteRadial {R' M B W : ℝ} (hR : 0 < R) (hR' : R < R')
    (hg : R'*ρ < 1) (hM : 0 ≤ M) (hB : (M+1)*Real.exp W ≤ B) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ),
      Clase D C ρ → Campos D μ →
      (∀ z ∈ Metric.closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      (∀ y : ℂ, ‖y‖ = R' → ‖parcialesZ D y‖ ≤ M) → Mayorante D P R B := by
  filter_upwards [mayoranteDeCrecimiento (coste C ρ R') hR hR' hM hB] with s hs
  intro D P h f hp hm
  exact hs D P hp (parcialesDeBorde (hR.trans hR') hm)
    (crecimientoGamma h (hR.trans hR').le hg f)

/-- Basta una matriz con columnas ortonormales que sean de suma cero
    en los modos no nulos. No se impone nada a la suma del núcleo. -/
structure Marco (D : Fin s → Fin s → ℝ) where
  U : Fin s → Fin s → ℂ
  orto : ∀ j k, ∑ i, U i j * conj (U i k) = if k = j then 1 else 0
  centro : ∀ j, sigma D j ≠ 0 → ∑ i, U i j = 0

theorem isometria (A : Marco D) (w : Fin s → ℂ) :
    ∑ i, ‖∑ j, A.U i j * w j‖^2 = ∑ j, ‖w j‖^2 := by
  have hs (v : ℂ) : ((‖v‖^2:ℝ):ℂ) = v * conj v := by
    rw [Complex.sq_norm,Complex.mul_conj]
  have he (i j k : Fin s) :
      A.U i j * w j * (conj (A.U i k) * conj (w k)) =
      A.U i j * conj (A.U i k) * (w j * conj (w k)) := by ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,hs,map_sum,map_mul,sum_mul,mul_sum,he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul,A.orto]
  simp

def amplitud (D : Fin s → Fin s → ℝ) (u : Ω → Fin s → ℂ) (x : Fin s → ℝ)
    (θ : Ω) (j : Fin s) : ℂ :=
  (Real.sqrt (sigma D j * max (x j) 0):ℂ) * u θ j

def campo (A : Marco D) (u : Ω → Fin s → ℂ) (x : Fin s → ℝ) (θ : Ω) (i : Fin s) : ℂ :=
  ∑ j, A.U i j * amplitud D u x θ j

theorem sumaCampo {Θ : Type*} (A : Marco D) (u : Θ → Fin s → ℂ) (x : Fin s → ℝ) (θ : Θ) :
    ∑ i, campo A u x θ i = 0 := by
  unfold campo
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_mul]
  by_cases h : sigma D j = 0
  · simp [amplitud,h]
  · rw [A.centro j h,zero_mul]

theorem normaCampo {Θ : Type*} (A : Marco D) {u : Θ → Fin s → ℂ} (hu : ∀ θ j, ‖u θ j‖ = 1)
    (x : Fin s → ℝ) (θ : Θ) :
    ∑ i, ‖campo A u x θ i‖^2 = energia D x := by
  unfold campo energia
  rw [isometria]
  refine sum_congr rfl fun j _ => ?_
  rw [amplitud,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (mul_nonneg (show 0 ≤ sigma D j from Real.sqrt_nonneg _)
    (le_max_right _ _))

/-- Las sumas y energías exigidas en Campos se deducen de los marcos
    singulares. La identidad de emparejamiento queda explícita. -/
def desdeMarcos (A B : Marco D) (u : Ω → Fin s → ℂ) (hu : ∀ θ j, ‖u θ j‖ = 1)
    (hw : ∀ v : ℂ, parcialesZ D (v^2) =
      ∫ x, (radial x:ℂ) * fase μ (campo A u) (campo B (fun θ j => conj (u θ j))) v x) :
    Campos D μ where
  a := campo A u
  b := campo B (fun θ j => conj (u θ j))
  sumaA := sumaCampo A u
  sumaB := sumaCampo B _
  normaA := normaCampo A hu
  normaB := normaCampo B (fun θ j => by simp [hu])
  wick := hw

end
end ReinasDoble.Borde
