import ReinasFila.CierreMeta
import ReinasFila.Momento
import ReinasFila.Origen
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

theorem mallas : LeyMallas := by
  intro X b ρ J lam cara fuera σ hf hx
  obtain ⟨_,_,hr,η,C,d₀,E,L,M,ι,γ,δ,U,N,_,_,_,_,_,_,_,_,_,ha,hf⟩ := hf
  obtain ⟨A,B,K,P,N₀,hA,hB,hK,hx⟩ := hx
  obtain ⟨Z,hZ⟩ := umbrales (K:=388) hr ha
  refine ⟨A,B,K,P,N+N₀+Z,hA,hB,hK,?_⟩
  intro n hn hp
  obtain ⟨D,hh⟩ := hf n (by omega) hp
  obtain ⟨_,hk⟩ := hZ n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  obtain ⟨D',L',p,F,hd,hp',hi,hk',he,hc⟩ := hx n (by omega) hp
  exact ⟨D',L',p,F,hd,hp',hi,hk',desdeCasillas hd he hr hz hc⟩

theorem cierreFila : LeyCierreFila := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b 𝔠 c₂ hj hf hx hi hd hr
  exact cierreActivo hj hf (mallas hf hx) hi hd hr

theorem cierreConCoste : LeyCierreConCoste := by
  intro X a ρ J lam cara fuera σ P det M₂ E L b 𝔠 c₂ α lado x F T T₀ hj hf hx hi h0 ho hr
  exact cierreFila hj hf hx hi (origenEnTableros h0 ho) hr

end
end ReinasFila
