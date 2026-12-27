import ReinasLeyHC2.AplicacionMeta
import ReinasLeyHC2.Union
import ReinasLeyHC2.Parada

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

theorem particionFija : LeyParticionFija := by
  intro X b ρ hr h
  obtain ⟨A,B,K,P,N,hA,hB,hK,hd⟩ := h
  let α := (ρ/4) / Real.exp (2*A)
  have hp : 0 < α := by unfold α; positivity
  have hgap : α * Real.exp (2*A) ≤ ρ / 4 :=
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le
  let R := 6*(P:ℝ) + 128*(P:ℝ)^4 + 64
  obtain ⟨Z,hZ⟩ := exists_nat_gt (R / α)
  refine ⟨A,B,α,K,N+Z,hA,hB,hp,hgap,hK,?_⟩
  intro n hn hn'
  obtain ⟨D,L,p,F,he,hm,hg,hs,hc⟩ := hd n (by omega) hn'
  refine ⟨p,F,radioVista D,hs,desdeActivos hn' hr hA hB.le he hg ?_ hc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have h1 : R / α ≤ (n : ℝ) := hZ.le.trans (Nat.cast_le.mpr (by omega))
  have h2 : R ≤ α * n := by rw [mul_comm]; exact (div_le_iff₀ hp).mp h1
  apply (div_le_iff₀ hn0).mpr
  refine le_trans ?_ h2
  have sz : (D.p:ℝ) ≤ P := by exact_mod_cast hm
  dsimp only [R]
  gcongr

theorem cierreActivo : LeyCierreActivo := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf ha hi hd hr
  exact cierreHC hJ hf (particionFija hf.2.2.1 ha) hi hd hr

end
end ReinasLeyHC2
