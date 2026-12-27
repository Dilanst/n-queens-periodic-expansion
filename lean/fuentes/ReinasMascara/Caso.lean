import ReinasMascara.CasoMeta
import ReinasMascara.Marco
import ReinasMascara.Puente
namespace ReinasMascara
open ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}


theorem fila : LeyFila := by
  intro C b c γ hC hb hc hγ hγ1
  obtain ⟨K,N,hK,hN⟩ := ReinasMascara.uniforme (div_pos hC hb) hc hγ
  refine ⟨K,N,hK,?_⟩
  intro n hn hn' D π p A V h
  refine ⟨?_,h.2⟩
  intro t ht ht' z hz hs hf
  obtain ⟨r,s,a,q,g,O,j,e,hr,hp,hA,hi,hi',he⟩ := h.1 t ht ht' z hz hs hf
  have hcontrol := hN n hn hn' hr (puente hn' hC hb hγ hγ1 hp)
  constructor
  · calc
      (∑ k ∈ columnas π t ht z, p t z k)
          = ∑ k ∈ columnas π t ht z, q (e k) := sum_congr rfl fun k hk => (he k hk).2.1
      _ = ∑ i ∈ (columnas π t ht z).image e, q i := (sum_image hi).symm
      _ = 1 := by rw [hi']; exact hp.eq j (mem_univ _)
  · intro k hk
    obtain ⟨h4,hw,ha⟩ := he k hk
    obtain ⟨_,_,_,_,_,hu⟩ := ReinasMascara.incremento hcontrol (hp.pos (e k)) h4
    rw [hw]
    exact hu _ _ hA ha

theorem aInsumos : LeyMacros := by
  intro d J lam cara fuera σ h
  obtain ⟨η,C,A,c,d₀,E,L,V,M,β,ι,γ,N,he,hC,hA,hc,hd,hE,hL,hM,hβ,hι,hγ,hγ1,h⟩ := h
  obtain ⟨K,R,hK,hR⟩ := fila hM hβ hι hγ hγ1
  refine ⟨η,C,A,c,d₀,E,L,V,K,N+R,he,hC,hA,hc,hd,hE,hL,hK.le,?_⟩
  intro n hn hp
  obtain ⟨hl,p,U,ha,hr⟩ := h n (by omega) hp
  exact ⟨hl,p,U,fun π => hR n (by omega) hp (ha π),hr⟩

theorem transferenciaMascara : ReinasMascara.LeyTransferencia := by
  intro d J lam cara fuera σ P det M₂ B T E L b hJ hf hi hd hr
  exact ReinasPaso.transferenciaFisica hJ (aInsumos hf) hi hd hr

theorem limiteMascara : LeyLimiteMascara := by
  intro d J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h1 h2
  exact ReinasPaso.limiteFisico hJ (aInsumos hf) hi hd hr h1 h2

end
end ReinasMascara
