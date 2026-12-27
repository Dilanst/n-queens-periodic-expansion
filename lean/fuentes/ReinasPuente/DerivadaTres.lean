import ReinasPuente.SuaveMeta
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ReinasPuente
open Filter Topology Finset ReinasFila.Fisico
noncomputable section
set_option maxHeartbeats 1800000

/-- Error del logaritmo hasta grado dos, dividido por el cuadrado.
La división de Lean por cero da exactamente la extensión continua. -/
def errorLogTres (x : ℝ) := (x + x^2 / 2 + Real.log (1-x)) / x^2

theorem errorLogTresCero : errorLogTres 0 = 0 := by simp [errorLogTres]

theorem errorLogTresContinuo : ContinuousAt errorLogTres 0 := by
  rw [ContinuousAt,errorLogTresCero,tendsto_zero_iff_abs_tendsto_zero]
  have h0 : Tendsto (fun x : ℝ => |x| / (1 - |x|)) (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt (fun x : ℝ => |x| / (1 - |x|)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hh.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
  have hsmall : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 :=
    by
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with x hx
      exact abs_lt.mpr hx
  filter_upwards [hsmall] with x hx
  change |errorLogTres x| ≤ |x| / (1 - |x|)
  by_cases he : x = 0
  · simp [he,errorLogTresCero]
  have e : |x + x^2/2 + Real.log (1-x)| ≤ |x|^3 / (1 - |x|) := by
    simpa [Finset.sum_range_succ,show (1:ℝ)+1 = 2 by norm_num] using
      Real.abs_log_sub_add_sum_range_le hx 2
  rw [errorLogTres,abs_div,abs_pow]
  refine (div_le_div_of_nonneg_right e (sq_nonneg _)).trans ?_
  have h : |x| ≠ 0 := abs_ne_zero.mpr he
  have h' : 1 - |x| ≠ 0 := (sub_pos.mpr hx).ne'
  apply le_of_eq
  field_simp
  rw [pow_succ |x| 2, sq_abs]
  ring

/-- Identidad de extensión para todo valor del peso, incluidos los pesos
que se anulan. Sólo se divide por la escala y el parámetro fuera de cero. -/
theorem descomponeTres {n : ℕ} (hn : 0 < n) (t a : ℝ) :
    tresLineas n t a = -3*a + t * (3*(n:ℝ)*a^2 *
      (1/2 + ((n:ℝ)*t*a)/2 + (1 - (n:ℝ)*t*a)*errorLogTres ((n:ℝ)*t*a))) := by
  have hlog (x : ℝ) :
      Real.log (1-x) = -x - x^2/2 + x^2 * errorLogTres x := by
    by_cases h : x = 0
    · simp [h]
    rw [errorLogTres,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
    ring
  by_cases ht : t = 0
  · simp [ht,tresLineas]
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [tresLineas,if_neg ht,hlog]
  field_simp
  ring

/-- La continuidad del segundo factor basta para la derivada del
producto con el parámetro en el origen. -/
theorem productoEnCero {A : ℝ → ℝ} (ha : ContinuousAt A 0) :
    HasDerivAt (fun t => t * A t) (A 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (ha.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  simp [smul_eq_mul,inv_mul_cancel_left₀ h]

theorem derivadaTres {n : ℕ} (hn : 0 < n) {q : ℝ → ℝ} {v : ℝ} (hq : HasDerivAt q v 0) :
    HasDerivAt (fun t => tresLineas n t (q t)) (-3*v + (3/2)*(n:ℝ)*(q 0)^2) 0 := by
  let X := fun t : ℝ => (n:ℝ)*t*q t
  let A := fun t : ℝ => 3*(n:ℝ)*(q t)^2 *
    (1/2 + X t / 2 + (1-X t)*errorLogTres (X t))
  have hc : ContinuousAt q 0 := hq.continuousAt
  have hx : ContinuousAt X 0 := by unfold X; fun_prop
  have hr : ContinuousAt (fun t => errorLogTres (X t)) 0 :=
    ContinuousAt.comp (f := X) (g := errorLogTres)
      (by simpa [X] using errorLogTresContinuo) hx
  have ha : ContinuousAt A 0 := by unfold A; fun_prop
  have hv : A 0 = (3/2)*(n:ℝ)*(q 0)^2 := by
    simp [A,X,errorLogTresCero]
    ring
  have hf : (fun t => tresLineas n t (q t)) = fun t => -3*q t + t*A t :=
    funext fun t => descomponeTres hn t (q t)
  rw [hf,← hv]
  exact (hq.const_mul (-3)).add (productoEnCero ha)

end
end ReinasPuente

