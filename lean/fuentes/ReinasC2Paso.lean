import ReinasCierreDos
import ReinasC2Paso.Empalme
import ReinasC2Paso.Ensamble
import ReinasC2Paso.Exterior

/-! Criterio de cierre para el predictor físico de segundo orden.
Los datos pendientes se conservan en el tipo de la conclusión. -/
namespace ReinasC2Paso
open ReinasEnlace
open ReinasCoste (sumasFinitas)
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000

def PendienteB5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Ensamble.Interior Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, Ensamble.Interior (Z.hija d hd)



theorem b5 : ReinasFisica.Cierre.B5 ↔ PendienteB5 := by
  rw [ReinasCierreDos.b5]
  simp only [ReinasCierreDos.PendienteB5,PendienteB5,Ensamble.redes]

theorem tasas (h5 : PendienteB5) (h6 : ReinasC2Paso.Empalme.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (b5.mpr h5) (ReinasC2Paso.Empalme.transferencia h6)

theorem objetivo (h5 : PendienteB5) (h6 : ReinasC2Paso.Empalme.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Paso.Exterior.traza atTop (𝓝 b) :=
  ((ReinasFisica.Cierre.objetivo (b5.mpr h5)
    (ReinasC2Paso.Empalme.transferencia h6)).trans
    ReinasTriple.Malla.reduce).trans ReinasC2Paso.Exterior.criterio

theorem unico (h5 : PendienteB5) (h6 : ReinasC2Paso.Empalme.Pendiente) :
    ObjetivoFinal ↔ ∀ a b, ReinasC2Paso.Exterior.Acumula a →
      ReinasC2Paso.Exterior.Acumula b → a = b :=
  ((ReinasFisica.Cierre.objetivo (b5.mpr h5)
    (ReinasC2Paso.Empalme.transferencia h6)).trans
    ReinasTriple.Malla.reduce).trans ReinasC2Paso.Exterior.unicidad

end
end ReinasC2Paso
