import ReinasTramo.Unido
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

theorem coefFrontera (u : CampoRaiz) (g : ℕ → ℝ → ℝ) {n : ℕ} {R : ℝ} {f : ℕ → ℂ → ℂ} (hr : 0 < R)
    (hrg : HasFPowerSeriesAt (g n) (FormalMultilinearSeries.ofScalars ℝ (fun i => u.coef i n)) 0) (ha : DifferentiableOn ℂ (f n) (Metric.closedBall 0 R))
    (he : ∀ t : ℝ, |t| < R → (f n (t:ℂ)).re = g n t) :
    ∀ j : ℕ, u.coef j n = (campoCauchy R f).coef j n := by
  have hh : HasFPowerSeriesAt (g n)
      (FormalMultilinearSeries.ofScalars ℝ (fun i => (campoCauchy R f).coef i n)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    let r : NNReal := ⟨R,hr.le⟩
    have hp := ha.hasFPowerSeriesOnBall (R:=r) (show (0:NNReal) < r from hr)
    have hm : (t:ℂ) ∈ EMetric.ball (0:ℂ) (r:ENNReal) := by
      rw [Metric.emetric_ball_nnreal, Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact ht
    have hs := Complex.hasSum_re (hp.hasSum_sub hm)
    rw [zero_add,← he t ht]
    simpa only [campoCauchy,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,sub_zero,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff,← Complex.ofReal_pow,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul] using hs
  intro j
  have hq := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff j)
    (hrg.eq_formalMultilinearSeries hh)
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hq

/-- Basta el control sobre la circunferencia. El acuerdo con la función
real solo se necesita en el interior. -/
theorem serieFrontera (u : CampoRaiz) (g : ℕ → ℝ → ℝ) {R M : ℝ}
    (hr : 0 < R) (hm : 0 ≤ M) (h : ∀ᶠ n : ℕ in atTop,
      u.valor n = g n (1/n) ∧
      HasFPowerSeriesAt (g n) (FormalMultilinearSeries.ofScalars ℝ (fun i => u.coef i n)) 0 ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 R) ∧
        (∀ z, ‖z‖ = R → ‖f z‖ ≤ M) ∧ (∀ t : ℝ, |t| < R → (f t).re = g n t)) :
    SumaAcotada u := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let f : ℕ → ℂ → ℂ := fun n => if hn : N ≤ n then (hN n hn).2.2.choose else 0
  have hf (n : ℕ) (hn : N ≤ n) :
      DifferentiableOn ℂ (f n) (Metric.closedBall 0 R) ∧
      (∀ z, ‖z‖ = R → ‖f n z‖ ≤ M) ∧ (∀ t : ℝ, |t| < R → (f n t).re = g n t) := by
    unfold f
    rw [dif_pos hn]
    exact (hN n hn).2.2.choose_spec
  have he := radioCauchy (R:=R) (M:=M) (N:=N) (f:=f) hr hm (fun n hn _ =>
    ⟨(hf n hn).1,(hf n hn).2.1⟩)
  obtain ⟨B,T,L,hB,hT,hL⟩ := sumaPorRadio he.2
  obtain ⟨j,hj⟩ := exists_nat_gt (1/R)
  refine ⟨B,T,N+L+j,hB,hT,?_⟩
  intro n hn hp
  have hnN : N ≤ n := by omega
  obtain ⟨ha,_,hx⟩ := hf n hnN
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hR : |1/(n:ℝ)| < R := by
    have hlt : 1/R < (n:ℝ) := hj.trans_le (Nat.cast_le.mpr (by omega : j ≤ n))
    rw [abs_of_pos (by positivity),div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hr).mp hlt
  have hv : (campoCauchy R f).valor n = u.valor n := (hx _ hR).trans (hN n hnN).1.symm
  have hc := coefFrontera u g hr (hN n hnN).2.1 ha hx
  obtain ⟨ht,hb⟩ := hL n (by omega) hp
  refine ⟨?_,fun i => by rw [hc i]; exact hb i⟩
  rw [← hv]
  apply ht.congr'
  filter_upwards with k
  unfold sumaMalla
  apply sum_congr rfl
  intro i _
  rw [hc i]

theorem serieAcotada (u : CampoRaiz) (g : ℕ → ℝ → ℝ) {R M : ℝ}
    (hr : 0 < R) (hm : 0 ≤ M) (h : ∀ᶠ n : ℕ in atTop,
      u.valor n = g n (1/n) ∧
      HasFPowerSeriesAt (g n) (FormalMultilinearSeries.ofScalars ℝ (fun i => u.coef i n)) 0 ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 R) ∧
        (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ M) ∧ (∀ t : ℝ, |t| ≤ R → (f t).re = g n t)) :
    SumaAcotada u := by
  apply serieFrontera u g hr hm
  filter_upwards [h] with n hn
  obtain ⟨hv,hs,f,hf,hb,he⟩ := hn
  exact ⟨hv,hs,f,hf,fun z hz => hb z hz.le,fun t ht => he t ht.le⟩

/-- Eliminar el término constante antes de aplicar Cauchy evita pedir
una cota uniforme de la acción al origen. -/
theorem centroAcotado (g : ℕ → ℝ → ℝ) {R M : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (h : ∀ᶠ n : ℕ in atTop, AnalyticAt ℝ (g n) 0 ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 R) ∧
        (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ M) ∧ (∀ t : ℝ, |t| ≤ R → (f t).re = g n t - g n 0)) :
    SumaAcotada (centra (campoDe g)) := by
  apply serieAcotada _ (fun n t => g n t - g n 0) hr hm
  filter_upwards [h] with n hn
  refine ⟨by simp [centra,campoDe],?_,hn.2⟩
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hn.1.hasFPowerSeriesAt] with t ht
  have hs : HasSum (fun i => (campoDe g).coef i n * t^i) (g n t) := by
    simpa only [campoDe,FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm] using ht
  have hc : HasSum (fun i : ℕ => if i = 0 then g n 0 else 0) (g n 0) := hasSum_ite_eq 0 _
  rw [zero_add]
  apply (hs.sub hc).congr_fun
  intro i
  simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,centra]
  by_cases hi : i = 0
  · subst i
    simp [campoDe]
  · simp only [if_neg hi,sub_zero,mul_comm]

end
end ReinasTramo

