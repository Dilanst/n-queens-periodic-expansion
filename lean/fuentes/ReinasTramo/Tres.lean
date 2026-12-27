import ReinasTramo.PerfilDiag
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Prolongación holomorfa del término de tres líneas. La pendiente de
log(1-z f(z)) en cero conserva el valor físico antes de aplicar Cauchy. -/
theorem tresDisco {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} {x : ℝ → ℝ}
    (ha : AnalyticOnNhd ℂ f discoP)
    (hb : ∀ z : ℂ, ‖z‖ ≤ radioDiag → ‖f z‖ ≤ 2*alto ∧ ‖z * f z‖ ≤ 1/100)
    (he : ∀ t : ℝ, |t| ≤ radioDiag → f t = ((n:ℂ) * (x t:ℂ))) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.closedBall 0 radioDiag) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ‖g z‖ ≤ 100*alto/n) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → g t = (tresLineas n t (x t):ℂ) := by
  let a := fun z : ℂ => 1 - z * f z
  let l := fun z : ℂ => Complex.log (a z)
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hzero : ‖(0:ℂ)‖ ≤ radioDiag := by rw [norm_zero];exact radioDiagPos.le
  have hf (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : AnalyticAt ℂ f z :=
    ha _ (by rw [discoP,Metric.mem_ball,dist_zero_right];exact hz.trans_lt radioDiagLt)
  have had (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : AnalyticAt ℂ a z :=
    analyticAt_const.fun_sub (analyticAt_id.fun_mul (hf z hz))
  have hs (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : a z ∈ Complex.slitPlane := by
    simp only [a,sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg]
    exact (hb z hz).2.trans_lt (by norm_num)
  have hl (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : AnalyticAt ℂ l z :=
    (had z hz).clog (hs z hz)
  have hder : deriv l 0 = -f 0 := by
    have h := ((hasDerivAt_id' (0:ℂ)).mul
      (hf _ hzero).differentiableAt.hasDerivAt).const_sub 1
    simpa [l,a] using (h.clog (hs _ hzero)).deriv
  have hds (z : ℂ) (hz : ‖z‖ ≤ radioDiag) :
      DifferentiableAt ℂ (dslope l 0) z := by
    by_cases h : z = 0
    · subst z
      obtain ⟨_,hp⟩ := hl _ hzero
      exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
    · exact (differentiableAt_dslope_of_ne h).mpr (hl z hz).differentiableAt
  have hm (z : ℂ) : z * dslope l 0 z = Complex.log (a z) := by
    simpa [smul_eq_mul,l,a] using sub_smul_dslope l 0 z
  refine ⟨fun z => 3 * a z * dslope l 0 z / n, ?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (((((had z hz).differentiableAt).const_mul 3).mul (hds z hz)).div_const _).differentiableWithinAt
  · intro z hz
    obtain ⟨hu,hz'⟩ := hb z hz
    have hslope : ‖dslope l 0 z‖ ≤ 3*alto := by
      by_cases heq : z = 0
      · subst z
        rw [dslope_same,hder,norm_neg]
        linarith only [hu,altoPos]
      · apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr heq)
        rw [← norm_mul,hm]
        simp only [a,sub_eq_add_neg]
        have h := Complex.norm_log_one_add_half_le_self
          (z := -(z * f z)) (by rw [norm_neg];exact hz'.trans (by norm_num))
        rw [norm_neg,norm_mul] at h
        linarith only [h,mul_le_mul_of_nonneg_left hu (norm_nonneg z)]
    have hA : ‖a z‖ ≤ 2 := by
      refine (norm_sub_le (1:ℂ) (z*f z)).trans ?_
      rw [norm_one]
      linarith only [hz']
    rw [norm_div,Complex.norm_natCast,norm_mul,norm_mul]
    apply div_le_div_of_nonneg_right _ hn''.le
    calc
      _ ≤ ‖(3:ℂ)‖ * 2 * (3 * alto) := mul_le_mul
        (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hslope (norm_nonneg _) (by positivity)
      _ ≤ _ := by norm_num;linarith only [altoPos]
  · intro t ht
    change 3 * a t * dslope l 0 t / (n:ℂ) = (tresLineas n t (x t):ℂ)
    by_cases ht0 : t = 0
    · subst t
      have h0 : f 0 = (n:ℂ) * (x 0:ℂ) := by simpa using he 0 ht
      rw [Complex.ofReal_zero,dslope_same,hder,h0]
      simp [a,tresLineas]
      field_simp
      <;> ring
    · have ht' : ‖(t:ℂ)‖ ≤ radioDiag := by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
      have hmul : (t:ℂ) * f t = (((n:ℝ)*t*x t:ℝ):ℂ) := by
        rw [he t ht]
        push_cast
        ring
      have hpos : 0 ≤ 1 - (n:ℝ)*t*x t := by
        have h := (hb t ht').2
        rw [hmul,Complex.norm_real,Real.norm_eq_abs] at h
        linarith only [(le_abs_self _).trans h]
      have ht'' : (t:ℂ) ≠ 0 := by exact_mod_cast ht0
      have hlog : dslope l 0 (t:ℂ) = Complex.log (a t) / t := by
        rw [eq_div_iff ht'',mul_comm,hm]
      rw [hlog,show a t = 1 - (t:ℂ)*f t from rfl,hmul,tresLineas,if_neg ht0,
        Complex.ofReal_mul _ (Real.log _),Complex.ofReal_log hpos]
      push_cast
      field_simp
      <;> ring_nf <;> simp

end
end ReinasTramo

