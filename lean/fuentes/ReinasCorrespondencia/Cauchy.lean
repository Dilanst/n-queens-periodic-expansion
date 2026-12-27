import ReinasExtraccion
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasOperador ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {f : ℂ → ℂ} {B R : ℝ}

theorem coefDeJet {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (k : ℕ) :
    jet f k = p.coeff k := by
  induction k generalizing f p with
  | zero => exact (hp.coeff_zero (fun _ => 1)).symm
  | succ k ih =>
    rw [jetSig,ih hp.has_fpower_series_dslope_fslope,FormalMultilinearSeries.coeff_fslope]

theorem cauchyDeJet (hr : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (he : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) (k : ℕ) :
    ‖jet f k‖ ≤ B / R^k := by
  let d : NNReal := ⟨R,hr.le⟩
  have h : 0 < d := hr
  have eq := coefDeJet ((hf.hasFPowerSeriesOnBall (R:=d) h).hasFPowerSeriesAt) k
  rw [eq]
  change ‖cauchyPowerSeries f 0 R k (fun _ => 1)‖ ≤ _
  rw [cauchyPowerSeries_apply]
  refine le_trans (b := R * ((1/R)^k * (R⁻¹ * B))) ?_ ?_
  · apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
    intro z hz
    have hz' : ‖z‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    rw [norm_smul,norm_smul,sub_zero,norm_pow,norm_div,norm_one,norm_inv,hz']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he z hz') (by positivity))
      (by positivity)
  · apply le_of_eq
    rw [div_pow,one_pow]
    field_simp
    ring

def fase (x : ℂ) := (‖x‖:ℂ) / x

theorem faseUno (x : ℂ) : ‖fase x‖ ≤ 1 := by
  rw [fase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  rw [div_self (norm_ne_zero_iff.mpr hx)]

theorem rectifica (x : ℂ) : fase x * x = (‖x‖:ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  exact div_mul_cancel₀ _ hx

/-- Una sola fase por átomo, fijada para el grado que se estima.
    Basta un supremo de la suma en la circunferencia. -/
theorem cauchyConjunto {ι : Type} {F : ι → ℂ → ℂ} {U : Finset ι}
    (hr : 0 < R) (hf : ∀ e ∈ U, DifferentiableOn ℂ (F e) (Metric.closedBall 0 R))
    (he : ∀ z : ℂ, ‖z‖ = R → ∑ e ∈ U, ‖F e z‖ ≤ B) (k : ℕ) :
    ∑ e ∈ U, ‖jet (F e) k‖ ≤ B / R^k := by
  let G := fun e z => fase (jet (F e) k) * F e z
  have hg (e) (h : e ∈ U) : DifferentiableOn ℂ (G e) (Metric.closedBall 0 R) :=
    (differentiableOn_const _).mul (hf e h)
  have hz : DifferentiableOn ℂ (fun z => ∑ e ∈ U, G e z) (Metric.closedBall 0 R) :=
    DifferentiableOn.sum (A:=G) hg
  have he' (z : ℂ) (h : ‖z‖ = R) : ‖∑ e ∈ U, G e z‖ ≤ B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (he z h))
    intro e _
    unfold G
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (faseUno _)
  have a (e) (h : e ∈ U) := (hf e h).analyticAt (Metric.closedBall_mem_nhds _ hr)
  have hsum : jet (fun z => ∑ e ∈ U, G e z) k = ((∑ e ∈ U, ‖jet (F e) k‖:ℝ):ℂ) := by
    rw [jetFinito U G (fun e h => analyticAt_const.mul (a e h)),Complex.ofReal_sum]
    exact sum_congr rfl fun e h => (jetEscala _ (a e h) k).trans (rectifica _)
  have h := cauchyDeJet hr hz he' k
  rw [hsum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact h

theorem jetConstante (z : ℂ) (k : ℕ) :
    jet (fun _ => z) (k+1) = 0 := by
  have hz : dslope (fun _ : ℂ => z) 0 = fun _ => 0 := by
    funext x
    by_cases h : x = 0
    · subst x; simp [dslope_same]
    · apply mul_left_cancel₀ h
      rw [zPendiente, sub_self, mul_zero]
  rw [jetSig,hz,jetNulo]

theorem jetCentrado (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jet (fun z => f z - f 0) (k+1) = jet f (k+1) := by
  simp only [sub_eq_add_neg]
  rw [jetSuma hf analyticAt_const,jetConstante,add_zero]

end
end ReinasCorrespondencia
