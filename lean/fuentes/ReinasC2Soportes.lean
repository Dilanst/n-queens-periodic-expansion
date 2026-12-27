import ReinasC2Soportes.Corte

/-! Criterio de llegada exclusivo del segundo orden. -/
namespace ReinasC2Soportes
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
open ReinasC2Paso ReinasCierreDos ReinasC2Avance
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700

open Topology ReinasC2Radios

theorem anterior (hc : ReinasC2Radios.Comparacion) : Corte.condicion :=
  Corte.necesario (ReinasC2Cambio.llegada hc)

theorem tasasIff : LeyTasasFisicas ↔ FilaCuarta 3 ∧ Corte.condicion :=
  ReinasTasas.tasasIff.trans (and_congr Iff.rfl Corte.equivalente)

theorem tasas (h₅ : ReinasC2Radios.PendienteB5) (hf : Corte.condicion) :
    LeyTasasFisicas :=
  tasasIff.mpr ⟨ReinasC2Radios.fila h₅,hf⟩

theorem objetivo (h₅ : ReinasC2Radios.PendienteB5) (hf : Corte.condicion) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) :=
  ((((ReinasC2Radios.exterior (ReinasC2Radios.fila h₅) (Corte.suficiente hf)).trans
    ReinasC2Avance.Traza.reduce).trans ReinasC2Gamma.Diagonal.reduce).trans
    ReinasC2Campo.Malla.reduce).trans ReinasC2Campo.Malla.reduceD

theorem segundo (h₅ : ReinasC2Radios.PendienteB5) (hf : Corte.condicion)
    (hu : ReinasC2Radios.Bandas.MediaFirmada) : ObjetivoFinal :=
  (objetivo h₅ hf).mpr (ReinasC2Radios.Bandas.desdeMediaFirmada hu)

end
end ReinasC2Soportes
