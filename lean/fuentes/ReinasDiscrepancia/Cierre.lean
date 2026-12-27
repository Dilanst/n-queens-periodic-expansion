import ReinasDiscrepancia.CierreMeta
import ReinasDiscrepancia.Congela
import ReinasDiscrepancia.Historia
import ReinasDiscrepancia.Signos
import ReinasDiscrepancia.Brecha
import ReinasDiscrepancia.Fibras
import ReinasDiscrepancia.Origen
import ReinasDiscrepancia.Unido

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n t : ℕ}

theorem reconstruyeTC : LeyReconstruyeTC := by
  intro n t D π z q C c γ h
  refine ⟨h.pos,h.eq,h.dif,h.vac,h.bethe,?_⟩
  intro R G hRG
  rcases h.control R G hRG with hs|hs
  · obtain ⟨κ,hu,hκ⟩ := hs
    exact segundaSolape (bistocasticaReal hRG h.pos h.eq) hu hκ
  · obtain ⟨V,E,v,a,w,δ,e,r,g,hP,hV,hg,hr,h1,he,hv,hw,hc⟩ := hs
    rw [hP,hg]
    exact segundaSuma hV hr h1 (trazaSignos he hv hw hc)

theorem pasoTC : LeyPasoTC := by
  intro n J D X b ρ α C c γ U A d fuera L η δ B h
  refine ⟨monitorTC D b h.medida,?_,?_,h.momentos.elim momentosTC id,h.paso,h.llegada,h.salida⟩
  · intro π z hz
    obtain ⟨π',z',hi⟩ := h.inicio
    rw [h.medida,inicioTC D π π' z z']
    exact hi
  · intro π t ht z hz hr
    obtain ⟨h1,h2⟩ := h.interior π t ht z hz hr
    exact ⟨reconstruyeTC h1,h2⟩

theorem realizaTC : LeyRealizaTC := by
  intro X J b ρ lam cara fuera σ h
  obtain ⟨hb,hb',hr,η,C,A,c,d₀,E,L,M,ι,γ,α,U,N,hη,hC,hA,hc,hd,hE,hL,hM,hi,hg,hg',ha,hf⟩ := h
  refine ⟨hb,hb',hr,η,C,A,c,d₀,E,L,M,ι,γ,α,U,394,N,hη,hC,hA,hc,hd,hE,hL,hM,hi,hg,hg',ha,?_⟩
  intro n hn hn'
  obtain ⟨D,hD⟩ := hf n hn hn'
  exact pasoTC hD

theorem cierre : LeyCierre := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr
  have ht := ReinasMascara.transferenciaMascara hJ
    (ReinasMascara.entrada (ReinasTrayecto.ingreso (realizaTC hf))) hi (origenTC hd) hr
  exact criterioUnido ht

end
end ReinasDiscrepancia
