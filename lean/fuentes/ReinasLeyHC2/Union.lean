import ReinasLeyHC2.UnionMeta
import ReinasLeyHC2.Paso
import ReinasLeyHC2.Directa
import ReinasLeyHC2.ColaLocal

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset ArticuloA.Historias
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia
variable {Ω X ι : Type} {D : Niveles Ω X} {T t : ℕ} {x : X}

theorem controlLocal : LeyControlLocal := by
  intro Ω X ι D n T malo F Δ A B α ρ h hc
  refine ⟨hc.inicio,?_⟩
  intro a ha bad z
  obtain ⟨he,hz⟩ := leyRutaVisible h a ha
  have hu : malo (z T) := by
    change malo (estadoTrasPrefijo D.raiz a.2 T)
    rw [he]
    exact bad
  refine ⟨T,fun t => Δ (z t),le_rfl,hc.detecta (z T) (hz T le_rfl) hu,
    fun t ht => ⟨ht,hz t ht.le⟩,?_,fun t ht => hc.domina t ht (z t) (hz t ht)⟩
  intro i t ht
  exact (leyDeriva h hc i t ht (z t) (hz t ht.le)).1

theorem colaTablero : LeyColaTablero := by
  intro X J b ρ lam cara fuera σ hf hx
  obtain ⟨_,_,hr,η,C,d₀,E,L,M,ι,γ,δ,U,N,_,_,_,_,_,_,_,_,_,ha,hf⟩ := hf
  obtain ⟨A,B,α,K,N₀,hA,hB,hα,hres,hK,hx⟩ := hx
  obtain ⟨c,cp,Z,tail⟩ := colaLocal hA (show 0 < 2*B by positivity) hα hres hK
  obtain ⟨P,hP⟩ := umbrales (K:=388) hr ha
  refine ⟨K,c,N+N₀+Z+P,hK,cp,?_⟩
  intro n hn hp
  obtain ⟨D,hh⟩ := hf n (by omega) hp
  obtain ⟨_,hk⟩ := hP n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  obtain ⟨p,F,Δ,card,hc⟩ := hx n (by omega) hp
  have ho := leyTablero hr hz
  let R := tablero (X n) b ρ
  let T := parada b n
  have ht : T ≤ 2*n := by unfold T parada; omega
  have size : (Fintype.card (Fin p) : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) := by
    simpa only [Fintype.card_fin] using card
  have cost := tail n (by omega) T ht (nucleo R) R.raiz
    (fun t x => t < T ∧ llegaHC R t x) (fun i _ => F i)
    (fallaRuta (X n) b ρ) size (leyNucleo R)
    (fun i t x ok => (leyDeriva ho hc i t ok.1 x ok.2).2) (controlLocal ho hc)
  rw [leyMasaHC hh.medida hr hz,neg_mul]
  exact cost

theorem cierreHC : LeyCierreHC := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf hc hi hd hr
  exact cierreDirecto hJ hf (colaTablero hf hc) hi hd hr

end
end ReinasLeyHC2
