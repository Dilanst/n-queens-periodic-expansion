import ReinasPuente.Tramo
import ReinasMomentos.RadioCauchy
import Mathlib.Analysis.Analytic.Uniqueness
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

def desplaza (f : ℕ → ℝ → ℝ) (r n : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (campoDe f).coef r n
  else (f n t - ∑ i ∈ range r, (campoDe f).coef i n * t^i) / t^r

def juntos (n : ℕ) (t : ℝ) : ℝ :=
  -desplaza campoJ 1 n t - desplaza campoL 2 n t + desplaza campoB 0 n t

def estacion := estacionarios Efis Lfis bfis

def W (n : ℕ) (t : ℝ) : ℝ := juntos n t - estacion 0 n

def unidos : CampoRaiz where
  valor n := juntos n (1/n)
  coef := estacion

theorem valorUnido (n : ℕ) (hp : 0 < n) :
    unidos.valor n = -(n:ℝ)*(Efis.valor n - Efis.coef 0 n) -
    (n:ℝ)^2 * (Lfis.valor n - Lfis.coef 0 n - Lfis.coef 1 n / n) + bfis.valor n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  have hu : 1/(n:ℝ) ≠ 0 := by positivity
  simp only [unidos,juntos,desplaza,if_neg hu,Efis,Lfis,bfis,campoDe,sum_range_succ,sum_range_zero,
    zero_add,pow_zero,pow_one,mul_one,sub_zero,div_one]
  field_simp
  <;> ring

theorem restoUnido (k n : ℕ) (hp : 0 < n) :
    RestoCampo (centra unidos) k n = defecto k n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  have e := subeCampo Efis.coef k n hn
  have l := subeCampo Lfis.coef (k+1) n hn
  have l' := subeCampo (subir Lfis.coef) k n hn
  rw [constanteCampo (subir Efis.coef)] at e
  rw [← l] at l'
  rw [constanteCampo (subir (subir Lfis.coef))] at l'
  rw [centro.1,RestoCampo,valorUnido n hp]
  change _ - sumaMalla (estacionarios Efis Lfis bfis) k n = _
  rw [constanteCampo,coefCampos]
  unfold defecto RestoCampo
  rw [constanteCampo bfis.coef]
  simp only [estacionarios,subir] at e l l' ⊢
  rw [show (n:ℝ)^2 * (Lfis.valor n - Lfis.coef 0 n - Lfis.coef 1 n / n) = (n:ℝ)^2 * (Lfis.valor n - Lfis.coef 0 n) - n*Lfis.coef 1 n by field_simp; ring]
  linear_combination -e - l'

theorem sumaDesplaza {f : ℕ → ℝ → ℝ} {n : ℕ}
    (ha : AnalyticAt ℝ (f n) 0) (r : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun i => (campoDe f).coef (i+r) n * t^i) (desplaza f r n t) := by
  filter_upwards [hasFPowerSeriesAt_iff.mp ha.hasFPowerSeriesAt] with t ht
  have h : HasSum (fun i => (campoDe f).coef i n * t^i) (f n t) := by
    simpa only [campoDe,FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm] using ht
  by_cases hz : t = 0
  · subst t
    rw [desplaza,if_pos rfl]
    convert hasSum_single (f:=fun i => (campoDe f).coef (i+r) n * (0:ℝ)^i) 0 (fun i hi => by simp [zero_pow hi]) using 1
    simp
  rw [desplaza,if_neg hz]
  apply (((hasSum_nat_add_iff' r).mpr h).div_const (t^r)).congr_fun
  intro i
  rw [pow_add]
  field_simp
  <;> ring

def RegularCero (n : ℕ) : Prop :=
  AnalyticAt ℝ (campoJ n) 0 ∧ AnalyticAt ℝ (campoL n) 0 ∧ AnalyticAt ℝ (campoB n) 0

theorem serieW {n : ℕ} (h : RegularCero n) :
    HasFPowerSeriesAt (W n)
      (FormalMultilinearSeries.ofScalars ℝ (fun i => (centra unidos).coef i n)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [sumaDesplaza h.1 1,sumaDesplaza h.2.1 2,sumaDesplaza h.2.2 0] with t e l b
  have hs := (e.neg.sub l).add b
  have hc : HasSum (fun i : ℕ => if i = 0 then estacion 0 n else 0) (estacion 0 n) :=
    hasSum_ite_eq 0 _
  rw [zero_add]
  apply (hs.sub hc).congr_fun
  intro i
  simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,centra,unidos]
  by_cases hi : i = 0
  · subst i
    simp [estacion,estacionarios,Efis,Lfis,bfis]
  · simp only [if_neg hi,sub_zero,estacion,estacionarios,Efis,Lfis,bfis,Nat.add_zero]
    ring

end
end ReinasTramo
