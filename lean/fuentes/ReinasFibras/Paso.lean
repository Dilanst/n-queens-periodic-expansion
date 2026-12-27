import ReinasFibras.PotencialTubo
import ReinasFibras.Menores

namespace ReinasFibras.Paso
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior ReinasRefina ReinasFirmada
open ReinasFibras.Tubo (Faltan catalogoPorLazos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800

/-- La parte restante sólo compara las sumas finitas centradas y sus
extremos en el motor físico. Las constantes M y N siguen al corte m. -/
def Exterior : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ B : ℝ, 1 ≤ B → ∀ A : ℝ, 2 ≤ A → ∃ δ : ℝ, 0 < δ ∧
    ∀ (r : ℝ) (p : ℕ), Escala B (6/b) r p → 4*r ≤ δ → ∀ J : ℕ, 3 ≤ J →
    ∃ a : ℝ, 0 < a ∧ ∀ ρ, 0 < ρ → ρ ≤ a →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        PesosFila n (n-t) (vivas π t z) B →
        ∀ Z : MotoresFila n (n-t) (π ⟨t,h⟩).val J p b B (6/b) r (vivas π t z),
          TieneTubo Z A → Faltan Z t M

theorem porRamas (h : Exterior) : RestoTubo := by
  intro b hb hb' B hB A hA
  obtain ⟨δ,hδ,h⟩ := h b hb hb' B hB A hA
  refine ⟨δ,hδ,?_⟩
  intro r p e hr J hJ
  obtain ⟨a,ha,h⟩ := h r p e hr J hJ
  let W := 76800*(2*(2*A))^2*B/4915200
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (corteComun (B:=W) hb hb' J)
  refine ⟨a,ha,?_⟩
  intro ρ hp hp'
  obtain ⟨m₀,hm⟩ := h ρ hp hp'
  refine ⟨m₀,?_⟩
  intro m h₀
  obtain ⟨M,N,hN⟩ := hm m h₀
  refine ⟨ReinasFibras.Tubo.precio A (6/b) B M,N₀+N,?_⟩
  intro n hn hn' π t ht hs z hz hx hdev hw
  obtain ⟨hs₁,hs₂,_⟩ := hN₀ n (by omega) π t hs z
  have hu : 76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) := by
    dsimp only [W] at hs₂
    linarith only [hs₂]
  exact catalogoPorLazos hA hB hs₁ hu hw (hN n (by omega) hn' π t ht hs z hz hx hdev hw)

theorem exterior (h : Exterior) : FilaCuarta 3 := filaDeTubo (porRamas h)

/-- Estas dos implicaciones usan los exponentes originales. -/
theorem transfiere (he : Exterior) (hi : ReinasFibras.Hoja.InteriorPrefijo) :
    FilaCuarta 3 ∧ LlegaTres 2 := ⟨exterior he,ReinasFibras.Hoja.transferencia hi⟩

end
end ReinasFibras.Paso
