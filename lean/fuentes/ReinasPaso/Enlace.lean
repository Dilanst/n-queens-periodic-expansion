import ReinasPaso.EnlaceMetaV2
import ReinasPaso.Puente
import ReinasPaso.Cierre
import ReinasPaso.Filas
import ReinasPaso.Raiz
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem desdeProb : LeyDesdeProb := by
  intro d J lam cara fuera σ h
  obtain ⟨η,C,A,c,d₀,E,L,V,G,N,he,hC,hA,hc,hd,hE,hL,hG,h⟩ := h
  refine ⟨η,C,Real.exp (V+G)*A,c,d₀,E,L,N,he,hC,by positivity,hc,hd,hE,hL,?_⟩
  intro n hn hp
  obtain ⟨hl,q,U,hb,hq⟩ := h n hn hp
  refine ⟨?_,hl⟩
  rw [mul_assoc]
  exact (cambiaMala hp hl.2.1.le hG hb).trans
    (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)

theorem pasoFisico : LeyPasoFisico := by
  intro d J lam cara fuera σ ℓ u hJ hf hr
  obtain ⟨D,hp,hd⟩ := motorFisico hf
  apply uneDos (viaDeCortas hJ hd)
  rw [funext hp]
  exact hr

theorem transferenciaDos : LeyTransferenciaDos := by
  intro d J lam cara fuera σ P det M₂ B T E L b hJ hf hi hd hr
  exact pasoFisico hJ (desdeProb hf) (raizNeta hJ.1 hi hd hr)

theorem coeficienteDos : LeyC2 := by
  intro d J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h1 h2
  exact extrae (transferenciaDos hJ hf hi hd hr) h1 h2

theorem porPartes : LeyC2Partes := by
  intro d J lam cara fuera σ P det M₂ B T E L b d₀ d₁ τ₂ τ₃ hJ hf hi hd hr ha hb hc he
  exact coeficienteDos hJ hf hi hd hr
    (juntaPlana (a := estacionarios E L b) (B := B) (j := 1) ha hb) (hc.add he)

end
end ReinasPaso
