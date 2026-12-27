import ReinasC2Avance.Radio
import ReinasC2Avance.Interior
import ReinasC2Avance.Traza

/-! La existencia física sólo se deduce con los dos certificados
de ramas y llegada, y la unicidad del límite de la traza reducida. -/
namespace ReinasC2Avance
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
      ReinasC2Avance.Interior.Cruce Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, ReinasC2Avance.Interior.Cruce (Z.hija d hd)



theorem ramas : ReinasC2Paso.PendienteB5 ↔ PendienteB5 := by
  simp only [ReinasC2Paso.PendienteB5,PendienteB5,ReinasC2Avance.Interior.criterio]

theorem b5 : ReinasFisica.Cierre.B5 ↔ PendienteB5 := ReinasC2Paso.b5.trans ramas

theorem tasas (h5 : PendienteB5) (h6 : ReinasC2Avance.Llegada.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasC2Paso.tasas (ramas.mpr h5) (ReinasC2Avance.Llegada.entrada h6)

theorem objetivo (h5 : PendienteB5) (h6 : ReinasC2Avance.Llegada.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Avance.Traza.pendiente atTop (𝓝 b) :=
  ((ReinasFisica.Cierre.objetivo (b5.mpr h5)
    (ReinasC2Avance.Llegada.transferencia h6)).trans
    ReinasTriple.Malla.reduce).trans ReinasC2Avance.Traza.reduce

open ReinasC2Paso.Exterior (traza trazaResto)
open ReinasC2Avance.Traza (quitaEjes limiteEjes)

def Acumula (b : ℝ) := ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
  Tendsto (ReinasC2Avance.Traza.pendiente ∘ φ) atTop (𝓝 b)

theorem traslada {a b : ℝ} (ha : Tendsto ReinasC2Avance.Traza.ejes atTop (𝓝 a))
    (hb : ReinasC2Paso.Exterior.Acumula b) : Acumula (b+a/4) := by
  obtain ⟨φ,hφ,h⟩ := hb
  refine ⟨φ,hφ,(h.add ((ha.comp hφ).div_const 4)).congr' ?_⟩
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with i hi
  change ReinasC2Paso.Exterior.traza (φ i) + ReinasC2Avance.Traza.ejes (φ i) / 4 = ReinasC2Avance.Traza.pendiente (φ i)
  unfold ReinasC2Paso.Exterior.traza
  rw [← trazaResto hi,quitaEjes hi,sub_add_cancel]

theorem existe : ∃ b, Acumula b := by
  obtain ⟨a,_,ha,_⟩ := limiteEjes
  obtain ⟨b,hb⟩ := ReinasC2Paso.Exterior.existe
  exact ⟨_,traslada ha hb⟩

theorem unico (h5 : PendienteB5) (h6 : ReinasC2Avance.Llegada.Pendiente) :
    ObjetivoFinal ↔ ∀ a b, Acumula a → Acumula b → a = b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (objetivo h5 h6).mp h
    rintro i j ⟨φ,hφ,hi⟩ ⟨ψ,hψ,hj⟩
    exact (tendsto_nhds_unique hi (hb.comp hφ)).trans (tendsto_nhds_unique (hb.comp hψ) hj)
  intro hu
  obtain ⟨a,_,ha,_⟩ := limiteEjes
  apply (ReinasC2Paso.unico (ramas.mpr h5) (ReinasC2Avance.Llegada.entrada h6)).mpr
  intro i j hi hj
  exact add_right_cancel (hu _ _ (traslada ha hi) (traslada ha hj))

end
end ReinasC2Avance
