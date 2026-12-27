import ReinasEquilibrio.Enlace
import ReinasEquilibrio.Simetrico
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

theorem discretos : LeyDiscretos := eligeSimetrico minimoSimetrico

theorem familia : LeyFamilia := conservaCalibre discretos

theorem energiaReal : LeyEnergiaReal := conEnergia familia

theorem cierreSinPerfil : LeyCierreSinPerfil := pasoAlCierre energiaReal

/-- Esta versión de la existencia se lee sin desplegar ninguna ley auxiliar. -/
theorem existeFisicoSimetrico :
    ∃ P : Perfil, Fisico P ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, P.fila t = P.columna t := by
  obtain ⟨P,hp,heq,_,_⟩ := energiaReal
  exact ⟨P,hp,heq⟩
end
end ReinasEquilibrio
