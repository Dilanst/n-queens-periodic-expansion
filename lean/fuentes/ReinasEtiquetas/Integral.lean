import ReinasFisica
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.Compact
open ReinasExtraccion

/-! La integral normalizada se construye sobre un intervalo fijo.
El tamaño vivo es el funcional afín s menos la masa borrada. -/
namespace ReinasEtiquetas.Integral
open Finset MeasureTheory Metric ReinasFisica.Coordenadas ReinasFisica.Gamma
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 1900
variable {s : ℕ} {b a c : ℝ}

def tam (x : E s) : ℂ := s - masa x

theorem tamAnalitico (x : E s) : AnalyticAt ℂ tam x :=
  analyticAt_const.sub (univ.analyticAt_sum (f:=fun e (y : E s) => y e)
    (fun e _ => coordenada x e))

theorem tamCero : tam (0 : E s) = s := by simp [tam,masa]

theorem tamBorra {U : Finset (Sit s)} (h : ejesLibres U) :
    tam (borra U) = ((s-(U.image Prod.fst).card : ℕ) : ℂ) := by
  have hu : U.card ≤ s := by
    rw [←card_image_of_injOn h.1]
    exact (card_le_univ _).trans (by simp)
  rw [tam,masa_borra,vivos h,Nat.cast_sub hu]

theorem tamCerca (x : E s) : ‖tam x - s‖ ≤ ‖x‖ := by
  rw [tam,sub_right_comm,sub_self,zero_sub,norm_neg,masa,PiLp.norm_eq_of_L1]
  exact norm_sum_le _ _

abbrev Banda (b a : ℝ) := C(↥(Set.Icc b a), ℂ)

def ext (h : b ≤ a) (f : Banda b a) (y : ℝ) : ℂ :=
  f (Set.projIcc b a h y)

theorem extCont (h : b ≤ a) (f : Banda b a) : Continuous (ext h f) :=
  f.continuous.comp continuous_projIcc

def lineal (h : b ≤ a) : Banda b a →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ y in Set.Icc b a, ext h f y
       map_add' := by
         intro f g
         exact integral_add (μ:=volume.restrict (Set.Icc b a))
           ((extCont h f).integrableOn_Icc) ((extCont h g).integrableOn_Icc)
       map_smul' := by
         intro z f
         exact integral_smul z (ext h f) } : Banda b a →ₗ[ℂ] ℂ)
    (volume.real (Set.Icc b a)) (by
      intro f
      rw [mul_comm]
      apply norm_setIntegral_le_of_norm_le_const_ae (measure_Icc_lt_top)
      exact Filter.Eventually.of_forall fun y => f.norm_coe_le_norm _)

def phi (hb : 0 < b) (a : ℝ) : Banda b a :=
  ⟨fun y => (((y.val)⁻¹ + Real.log y.val - 1 : ℝ) : ℂ),by
    have hz (y : ↥(Set.Icc b a)) : y.val ≠ 0 := (hb.trans_le y.property.1).ne'
    fun_prop (disch := exact hz)⟩

def jac (hb : 0 < b) (a : ℝ) : Banda b a :=
  ⟨fun y => ((y.val:ℂ)^2)⁻¹,by
    have hz (y : ↥(Set.Icc b a)) : (y.val:ℂ)^2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hb.trans_le y.property.1).ne')
    fun_prop (disch := exact hz)⟩

def dens (hb : 0 < b) (a : ℝ) (k : ℂ) : Banda b a :=
  jac hb a * NormedSpace.exp ℂ ((-k) • phi hb a)

theorem evalExp (f : Banda b a) (y : ↥(Set.Icc b a)) :
    (NormedSpace.exp ℂ f) y = Complex.exp (f y) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp ℂ (ContinuousMap.evalAlgHom ℂ ℂ y)
    (show Continuous (fun g : Banda b a => g y) from continuous_eval_const y) f

theorem evalDens (hb : 0 < b) (k : ℂ) (y : ↥(Set.Icc b a)) :
    dens hb a k y = nucleo k y.val := by
  rw [dens,ContinuousMap.mul_apply,evalExp]
  rfl

theorem densAnalitica (hb : 0 < b) (a : ℝ) (x : E s) :
    AnalyticAt ℂ (fun z : E s => dens hb a (tam z)) x := by
  have h : AnalyticAt ℂ (fun z : E s => (-tam z) • phi hb a) x :=
    (tamAnalitico x).neg.fun_smul analyticAt_const
  have hex := AnalyticAt.comp' (f:=fun z : E s => (-tam z) • phi hb a)
    (NormedSpace.exp_analytic (𝕂:=ℂ) ((-tam x) • phi hb a)) h
  exact (show AnalyticAt ℂ (fun _ : E s => jac hb a) x from analyticAt_const).mul hex

theorem integra (hb : 0 < b) (h : b ≤ a) (k : ℂ) (f : Banda b a) :
    lineal h (dens hb a k * f) =
    ∫ y in Set.Icc b a, nucleo k y * ext h f y := by
  change (∫ y in Set.Icc b a, ext h (dens hb a k * f) y) = _
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  change (dens hb a k * f) (Set.projIcc b a h y) = nucleo k y * f (Set.projIcc b a h y)
  rw [ContinuousMap.mul_apply,evalDens,Set.projIcc_of_mem h hy]

theorem mediaAnalitica {F : E s → Banda b a} {x : E s} (hb : 0 < b) (h : b ≤ a)
    (hf : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun z => ∫ y in Set.Icc b a, nucleo (tam z) y * ext h (F z) y) x := by
  simp_rw [← integra hb h]
  exact ((lineal h).analyticAt _).comp ((densAnalitica hb a x).mul hf)

theorem masaAnalitica (hb : 0 < b) (h : b ≤ a) (x : E s) :
    AnalyticAt ℂ (fun z => ∫ y in Set.Icc b a, nucleo (tam z) y) x := by
  have he := mediaAnalitica (F:=fun _ : E s => (1:Banda b a)) (x:=x) hb h analyticAt_const
  simpa [ext] using he

end
end ReinasEtiquetas.Integral



/-! Truncación en el tamaño original. Los v vértices conservan una sola
masa cada uno. p es el número de aristas, p = v + ℓ. Se incluye el
precio de las composiciones y emparejamientos en la constante A. -/
namespace ReinasEtiquetas.Exceso
open Finset Metric
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

variable {m l v q : ℕ} {A L : ℝ}

def coste (A : ℝ) : ℝ := 6*(A * Real.exp 1)^3

def grupo (A : ℝ) (m l v : ℕ) : ℝ :=
  ((m:ℝ)^v / v.factorial) * (A * (↑(v+l):ℝ)/m)^(v+l)

theorem positivo (h : 1 ≤ A) : 0 < coste A := by
  unfold coste
  have : 0 < A := by linarith
  positivity

theorem separa (hm : 0 < m) :
    grupo A m l v =
    A^(v+l) * ((↑(v+l):ℝ)^v / v.factorial) * ((↑(v+l):ℝ)/m)^l := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  unfold grupo
  rw [div_pow,mul_pow,pow_add (↑(v+l):ℝ),pow_add (m:ℝ),div_pow]
  field_simp
  ring

theorem porGrupo (ha : 1 ≤ A) (hm : 0 < m) (hv : v ≤ 2*l) :
    grupo A m l v ≤ (coste A/2*l/m)^l := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hp : 1 ≤ A*Real.exp 1 := one_le_mul_of_one_le_of_one_le ha he
  have hv' : (↑(v+l):ℝ) ≤ 3*(l:ℝ) := by exact_mod_cast (show v+l ≤ 3*l by omega)
  have ha' : 0 ≤ A := by linarith
  have hw := Real.pow_div_factorial_le_exp (↑(v+l):ℝ) (show 0 ≤ (↑(v+l):ℝ) by positivity) v
  rw [← mul_one (↑(v+l):ℝ), Real.exp_nat_mul, mul_one] at hw
  rw [separa hm]
  calc
    _ ≤ (A*Real.exp 1)^(v+l) * (3*l/m:ℝ)^l := by
      rw [mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity))
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hv' (by positivity)) l) (by positivity) (by positivity)
    _ ≤ (A*Real.exp 1)^(3*l) * (3*l/m:ℝ)^l :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (by positivity)
    _ = _ := by
      rw [pow_mul,←mul_pow]
      unfold coste
      congr 1
      ring

def pieza (V : ℕ → ℕ → ℂ) (l : ℕ) := ∑ v ∈ range (2*l), V l (v+1)

theorem porExceso {V : ℕ → ℕ → ℂ} (ha : 1 ≤ A) (hm : 0 < m) (hl : 1 ≤ l)
    (h : ∀ v, 1 ≤ v → v ≤ 2*l → ‖V l v‖ ≤ grupo A m l v) :
    ‖pieza V l‖ ≤ (coste A*l/m)^l := by
  have hcount : (2*l:ℝ) ≤ (2:ℝ)^l := by
    rcases l with _|l
    · omega
    have hh : 2*(l+1) ≤ 2^(l+1) := by
      rw [pow_succ,mul_comm 2]
      exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self)
    exact_mod_cast hh
  have h0 := positivo ha
  calc
    _ ≤ ∑ _v ∈ range (2*l), (coste A/2*l/m)^l := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
      have : v+1 ≤ 2*l := mem_range.mp hv
      exact (h _ (by omega) this).trans (porGrupo ha hm this)
    _ = (2*l:ℝ) * (coste A/2*l/m)^l := by simp
    _ ≤ (2:ℝ)^l * (coste A/2*l/m)^l := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [←mul_pow]; congr 1; ring

def suma (V : ℕ → ℕ → ℂ) (q : ℕ) := ∑ i ∈ range q, pieza V (i+1)
theorem cola {V : ℕ → ℕ → ℂ} (ha : 1 ≤ A) (hm : 0 < m)
    (hc : 4 * coste A * q ≤ (m:ℝ))
    (h : ∀ l, 1 ≤ l → l ≤ q → ∀ v, 1 ≤ v → v ≤ 2*l → ‖V l v‖ ≤ grupo A m l v) :
    ‖suma V q‖ ≤ 2 * coste A / m := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h0 := positivo ha
  calc
    _ ≤ ∑ i ∈ range q, coste A / (m:ℝ) * (1/2:ℝ)^i := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      have hq : i+1 ≤ q := mem_range.mp hi
      have he : (↑(i+1):ℝ) ≤ (2:ℝ)^i := by
        exact_mod_cast (show i+1 ≤ 2^i from Nat.lt_two_pow_self)
      have hr : coste A * (↑(i+1):ℝ)/m ≤ 1/4 := by
        have hz : (↑(i+1):ℝ) ≤ q := by exact_mod_cast hq
        rw [div_le_iff₀ hm']
        linarith only [hc,mul_le_mul_of_nonneg_left hz h0.le]
      refine (porExceso ha hm (by omega : 1 ≤ i+1) (h _ (by omega) hq)).trans ?_
      rw [pow_succ]
      calc
        _ ≤ (1/4:ℝ)^i * (coste A * (2:ℝ)^i/m) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hr i)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he h0.le) hm'.le)
            (by positivity) (by positivity)
        _ = _ := by rw [show (1/2:ℝ) = 1/4*2 by norm_num,mul_pow];ring
    _ ≤ _ := by
      rw [←mul_sum,show 2 * coste A / (m:ℝ) = coste A/m*2 by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := geom_sum_mul (1/2:ℝ) q
      linarith [show 0 ≤ (1/2:ℝ)^q by positivity]


/-- Precio de la suma completa de los excesos en un punto. -/
def acopla (m q : ℕ) (A : ℝ) (d S : ℂ) : Prop :=
  ∃ V : ℕ → ℕ → ℂ, S = d*(1+suma V q) ∧
    ∀ l, 1 ≤ l → l ≤ q → ∀ v, 1 ≤ v → v ≤ 2*l → ‖V l v‖ ≤ grupo A m l v

theorem errores {d S : ℂ} (ha : 1 ≤ A) (hm : 0 < m)
    (hc : 4 * coste A * q ≤ (m:ℝ)) (hl : 2 * coste A ≤ (m:ℝ))
    (hd : ‖d‖ ≤ L) (h : acopla m q A d S) :
    ‖S-d‖ ≤ 2 * L * coste A / m ∧ ‖S‖ ≤ 2 * L := by
  obtain ⟨V,rfl,hv⟩ := h
  have hx := cola ha hm hc hv
  have hL := (norm_nonneg d).trans hd
  have h1 : ‖suma V q‖ ≤ 1 := hx.trans ((div_le_one (by positivity)).mpr hl)
  constructor
  · rw [mul_add,mul_one,add_sub_cancel_left,norm_mul]
    refine (mul_le_mul hd hx (norm_nonneg _) hL).trans_eq ?_
    ring
  rw [norm_mul]
  have h2 : ‖1+suma V q‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith
  rw [mul_comm (2:ℝ) L]
  exact mul_le_mul hd h2 (norm_nonneg _) hL

end
end ReinasEtiquetas.Exceso

