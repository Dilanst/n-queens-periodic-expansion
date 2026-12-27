import ReinasTramo.ProductoDet
import ReinasTramo.EntradaVariacion
import ReinasTramo.Origen
import ReinasTramo.Regular
import ReinasTramo.Serie
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000


/-- La inversión se hace una sola vez en cero. Schwarz permite fijar el
radio después de conocer el coste de esta inversión. -/
theorem serieB : SumaAcotada (centra bfis) := by
  obtain ⟨K,hK,hL⟩ := inversaCero
  let ε := 1/(18*(1+6*K))
  have he : 0 < ε := by unfold ε; positivity
  have hs : 6*ε*(1+6*K) ≤ 1/3 := by
    unfold ε
    have hh : 0 < 1+6*K := by positivity
    rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<18*(1+6*K))]
    exact le_of_eq (by ring)
  obtain ⟨r,hr,hA⟩ := radioEntrada ε he
  apply centroAcotado campoB hr (show (0:ℝ) ≤ 1/2 by norm_num)
  filter_upwards [hL,regularEventual,eventually_ge_atTop 128] with n hl hreg hn
  obtain ⟨L,hinv,hb⟩ := hl
  obtain ⟨A,hD,hW,hreal⟩ := hA n hn
  have hp : 0 < n := by omega
  obtain ⟨hz,hz'⟩ := hreal 0 (by simpa using hr.le)
  rw [Complex.ofReal_zero] at hz
  have hi : L * A 0 = 1 := by rw [hz,hinv]
  obtain ⟨hd,hu⟩ := logDetDisco A L hp (cardRaizDiag _) hK he.le hs hi hb hW hD
  refine ⟨hreg.2.2,fun z => Complex.log ((A z).det / (A 0).det) / 2,hd.div_const _,?_,?_⟩
  · intro z h
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (hu z (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
      (by norm_num)
  intro t ht
  obtain ⟨htA,ht'⟩ := hreal t ht
  have htD : (t:ℂ) ∈ Metric.closedBall (0:ℂ) r := by
    simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht
  have hnz := Complex.slitPlane_ne_zero (logDetCociente (A t) (A 0) L hp
    (cardRaizDiag _) hK he.le hs hi hb (hW _ htD)).2.2
  rw [htA,hz] at hnz
  obtain ⟨htn,hzn⟩ := div_ne_zero_iff.mp hnz
  have htL := normalLog ht' htn
  have hzL := normalLog hz' hzn
  change (Complex.log ((A t).det / (A 0).det) / 2).re = _
  rw [htA,hz,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr htn) (norm_ne_zero_iff.mpr hzn),
    ← Complex.log_re (normal n t).det, ← Complex.log_re (normal n 0).det,htL,hzL]
  ring

theorem serieL : SumaAcotada Lfis := by
  apply serieAcotada Lfis campoL radioDiagPos (show (0:ℝ) ≤ 1 by norm_num)
  filter_upwards [regularEventual,eventually_ge_atTop 128] with n ha hn
  refine ⟨rfl,?_,discoLocal hn⟩
  exact ha.2.1.hasFPowerSeriesAt

end
end ReinasTramo
