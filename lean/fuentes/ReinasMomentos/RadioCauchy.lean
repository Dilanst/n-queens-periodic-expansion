import ReinasMomentos.RadioCauchyMeta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem cotaCirculo {M R : ℝ} {f : ℂ → ℂ} (hr : 0 < R)
    (h : ∀ t : ℂ, ‖t‖ = R → ‖f t‖ ≤ M) (j : ℕ) :
    |((cauchyPowerSeries f 0 R).coeff j).re| ≤ M * (R⁻¹)^j := by
  let p := cauchyPowerSeries f 0 R
  have hb : ‖p.coeff j‖ ≤ ‖p j‖ := by
    have e := (p j).le_opNorm (fun _ => (1:ℂ))
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,one_pow,one_smul,
      norm_one,prod_const_one,mul_one] using e
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (f:=fun θ => ‖f (circleMap 0 R θ)‖) (C:=M) (by
      intro θ _
      rw [Real.norm_eq_abs,abs_norm]
      apply h
      simpa only [Metric.mem_sphere,dist_zero_right] using circleMap_mem_sphere 0 hr.le θ)
  have hp := Real.two_pi_pos
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hp] at hI
  have hav : (2*Real.pi)⁻¹ * (∫ θ : ℝ in (0)..(2*Real.pi), ‖f (circleMap 0 R θ)‖) ≤ M := by
    rw [inv_mul_le_iff₀ hp,mul_comm (2*Real.pi)]
    exact (le_abs_self _).trans hI
  refine (Complex.abs_re_le_norm _).trans (hb.trans ((norm_cauchyPowerSeries_le f 0 R j).trans ?_))
  rw [abs_of_pos hr]
  exact mul_le_mul_of_nonneg_right hav (by positivity)

theorem sumaCirculo {R : ℝ} {f : ℂ → ℂ} (hr : 0 < R)
    (h : DifferentiableOn ℂ f (Metric.closedBall 0 R)) {t : ℝ} (ht : |t| < R) :
    (f t).re = ∑' j, ((cauchyPowerSeries f 0 R).coeff j).re * t^j := by
  let r : NNReal := ⟨R,hr.le⟩
  have hh := h.hasFPowerSeriesOnBall (R:=r) (show (0:NNReal) < r from hr)
  have hm : (t:ℂ) ∈ EMetric.ball (0:ℂ) (r:ENNReal) := by
    rw [Metric.emetric_ball_nnreal, Metric.mem_ball, dist_zero_right, Complex.norm_real,Real.norm_eq_abs]
    exact ht
  have e := Complex.hasSum_re (hh.hasSum_sub hm)
  symm
  apply HasSum.tsum_eq
  simp only [sub_zero,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,zero_mul,sub_zero, mul_comm (t^_)] at e
  exact e

theorem radioCauchy : LeyRadioCauchy := by
  intro R M N f hr hm h
  have bound (n) (hn : N ≤ n) (hp : 0 < n) (j) :
      |(campoCauchy R f).coef j n| ≤ M * (R⁻¹)^j := cotaCirculo hr (h n hn hp).2 j
  obtain ⟨L,hL⟩ := exists_nat_gt (1/R)
  refine ⟨bound, R/2, 2*M, max L N,by positivity,by positivity,?_⟩
  intro n hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  refine ⟨fun k => ?_,?_⟩
  · have b (j) : |(campoCauchy R f).coef j n * (R/2)^j| ≤ M*(1/2:ℝ)^j := by
      rw [abs_mul,abs_of_pos (show 0 < (R/2)^j by positivity)]
      refine (mul_le_mul_of_nonneg_right (bound n (le_of_max_le_right hn) hp j)
        (by positivity : 0 ≤ (R/2)^j)).trans_eq ?_
      rw [mul_assoc, ← mul_pow,show R⁻¹*(R/2)=1/2 by field_simp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => b j).trans ?_)
    rw [← mul_sum, mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hm
    have g := geom_sum_mul (1/2:ℝ) k
    linarith only [g,show 0 ≤ (1/2:ℝ)^k by positivity]
  · have hnR : 1/R < (n:ℝ) := hL.trans_le (by exact_mod_cast le_of_max_le_left hn)
    have ht : |1/(n:ℝ)| < R := by
      rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ)), div_lt_iff₀ hn',mul_comm R]
      exact (div_lt_iff₀ hr).mp hnR
    exact sumaCirculo hr (h n (le_of_max_le_right hn) hp).1 ht

end
end ReinasMomentos
