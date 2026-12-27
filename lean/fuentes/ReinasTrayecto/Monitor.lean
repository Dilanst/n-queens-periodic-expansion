import ReinasTrayecto.MonitorMeta
import ReinasTrayecto.Objetivo
import ReinasTrayecto.Cambio
import ReinasTrayecto.Variacion
import ReinasTrayecto.Ruta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem pasoLinea : LeyPasoLinea := by
  intro n t π z j D ht hz hj hv
  have hp := borraLegal hz
  have hs : z ∈ sigueHijos π t (restringe π t z) :=
    mem_filter.mpr ⟨memPleno.mpr hz,rfl⟩
  obtain ⟨hk,he⟩ := leeHijo ht hs
  obtain ⟨hsub,hcard⟩ := cambio ht hp hk he.symm hj hv
  constructor
  · rw [←he,vivas,inserta] at hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩
  · have hn : 0 < n := by omega
    apply (variacion D.I (objetivo D (fraccion n t)) (objetivo D (fraccion n (t+1))) hn hsub hcard).trans
    unfold difLinea
    rw [show (6:ℝ)/n = 3/n+3/n by ring]
    linarith only [pasoObjetivo D ht]

theorem pasoMonitor : LeyPasoMonitor := by
  intro n X b K M π t ht z hz
  have ht' : t < n := lt_of_lt_of_le ht (Nat.sub_le n _)
  obtain ⟨ha,hb⟩ := M.avance π t ht z hz
  apply (M.maximo π _ ht z hz _).mpr
  rw [add_div]
  constructor
  · linarith only [hb,show (0:ℝ) ≤ 6/n by positivity]
  · intro j hv hj
    obtain ⟨hh,hl⟩ := pasoLinea (M.D j) ht' hz hj hv
    have h0 := ((M.maximo π t (Nat.le_of_succ_le ht) _ (borraLegal hz) _).mp le_rfl).2 j hh hj
    linarith only [ha,hl,h0]

theorem lectura : LeyLectura := by
  intro n X b K ρ hn M π t ht z hz hd j hv hj
  have h1 : fraccion n t ≤ 1 := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    exact (div_le_one h).mpr (by exact_mod_cast Nat.sub_le n t)
  have h0 : 0 ≤ fraccion n t := by unfold fraccion; positivity
  have hi := ((M.maximo π t ht z hz _).mp hd.le).2 j hv hj
  exact ⟨(M.D j).p,(M.D j).I,objetivo (M.D j) (fraccion n t),(M.D j).l,
    (le_add_of_nonneg_left (M.positiva π t ht z hz)).trans hi,
    (objetivoAcotado _ h0 le_rfl h1).1,(M.D j).total⟩

end
end ReinasTrayecto
