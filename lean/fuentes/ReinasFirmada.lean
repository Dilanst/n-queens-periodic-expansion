import ReinasFirmada.Reduccion
import ReinasFirmada.Compone
import ReinasFirmada.Estrella
import ReinasFirmada.PesosMedios
import ReinasFirmada.Catalogo
import ReinasFirmada.Cuadratica

namespace ReinasFirmada.Cierre
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

open ReinasRefina.Cierre ReinasFirmada.Doble

/-- La suma que queda se evalúa en una sola malla. No se exige que haya
un límite para cada sumando por separado. -/
theorem segundoInterior (b : ℝ) :
    Tendsto ReinasDoble.Reduccion.doble atTop (𝓝 b) ↔
      Tendsto interiorSolo atTop (𝓝 b) :=
  (ReinasDoble.Reduccion.mismaMeta despreciable).trans (sinDuplicar b)

theorem reduccionFisica (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto interiorSolo atTop (𝓝 b) := by
  rw [unicoLimite hf hl]
  exact exists_congr segundoInterior

theorem cierreConTubo (ht : RestoTubo) (hl : LlegaTres 2) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (b+corrDos) ↔
      Tendsto interiorSolo atTop (𝓝 b) :=
  (conValor (filaDeTubo ht) hl b).trans (sinDuplicar b)

end
end ReinasFirmada.Cierre
