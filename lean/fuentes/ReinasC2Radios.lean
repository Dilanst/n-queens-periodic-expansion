import ReinasC2Radios.Firma
import ReinasC2Radios.Caras
import ReinasC2Radios.Franja
import ReinasC2Radios.Bandas

/-! Transferencia de segundo orden. Las condiciones matemáticas que quedan
se conservan en la firma de los teoremas. -/
namespace ReinasC2Radios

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
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option maxRecDepth 1200
open ReinasCierreDos.Borde (bajoU bajoV)

def PendienteB5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      ReinasC2Campo.Marca.Componentes (gradoAux (ordenInsercion J n) J) ∧
      Firma.Compensa Z.padre ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, Firma.Compensa (Z.hija d hd)


theorem inserciones : PendienteB5 ↔ ReinasC2Campo.PendienteB5 := by
  unfold PendienteB5 ReinasC2Campo.PendienteB5
  simp only [Firma.fija]

theorem fila (h : PendienteB5) : FilaCuarta 3 :=
  ReinasRamas.Paso.transferencia (ReinasFisica.Cierre.reduce.mp
    (ReinasC2Campo.b5 (inserciones.mp h)))

/-- Son dos vías alternativas. Una usa ramas en caras de filas y la otra
sólo subconjuntos cubiertos de sitios de tamaño logarítmico. -/
def Comparacion : Prop := Caras.Pendiente ∨ Franja.Condicion

theorem llegada (h : Caras.Origen) (hc : Comparacion) : LlegaTres 2 := by
  rcases hc with hf | hl
  · exact Caras.llegada h hf
  exact Franja.llega (Caras.analitica h) hl

theorem tasas (h₅ : PendienteB5) (ht : Caras.Origen) (hc : Comparacion) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ⟨fila h₅,llegada ht hc⟩

theorem exterior (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b) := by
  have hi : ObjetivoFinal ↔ ReinasFibras.Cierre.Interior := by
    rw [ReinasFirmada.Cierre.reduccionFisica hf hl, ReinasFibras.Cierre.Interior]
    exact exists_congr ReinasFibras.Malla.reduce
  exact hi.trans ReinasTriple.Malla.reduce

theorem objetivo (h₅ : PendienteB5) (ht : Caras.Origen) (hc : Comparacion) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) :=
  ((((exterior (fila h₅) (llegada ht hc)).trans ReinasC2Avance.Traza.reduce).trans
      ReinasC2Gamma.Diagonal.reduce).trans ReinasC2Campo.Malla.reduce).trans
      ReinasC2Campo.Malla.reduceD

theorem unico (h₅ : PendienteB5) (ht : Caras.Origen) (hc : Comparacion) :
    ObjetivoFinal ↔ ∀ a b, ReinasC2Campo.Acumula a → ReinasC2Campo.Acumula b → a = b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (objetivo h₅ ht hc).mp h
    rintro i j ⟨φ,hφ,hi⟩ ⟨ψ,hψ,hj⟩
    exact (tendsto_nhds_unique hi (hb.comp hφ)).trans (tendsto_nhds_unique (hb.comp hψ) hj)
  intro hu
  obtain ⟨a,_,ha,_⟩ := ReinasC2Campo.Malla.limiteEnlace
  obtain ⟨d,_,hd,_⟩ := ReinasC2Campo.Malla.limiteTrazaD
  obtain ⟨t,_,ht',_⟩ := ReinasC2Gamma.Diagonal.limiteDiagonales
  obtain ⟨e,_,he,_⟩ := ReinasC2Avance.Traza.limiteEjes
  apply ((exterior (fila h₅) (llegada ht hc)).trans ReinasC2Paso.Exterior.unicidad).mpr
  intro i j hi hj
  have hu' := hu _ _ (ReinasC2Campo.traslada ha hd
    (ReinasC2Gamma.traslada ht' (ReinasC2Avance.traslada he hi)))
    (ReinasC2Campo.traslada ha hd (ReinasC2Gamma.traslada ht' (ReinasC2Avance.traslada he hj)))
  exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hu')))

theorem desdeBandas (h₅ : PendienteB5) (ht : Caras.Origen) (hc : Comparacion)
    (hu : Bandas.Oscilacion) : ObjetivoFinal :=
  (objetivo h₅ ht hc).mpr (Bandas.desdeOscilacion hu)

theorem desdeMedia (h₅ : PendienteB5) (ht : Caras.Origen) (hc : Comparacion)
    (hu : Bandas.MediaFirmada) : ObjetivoFinal :=
  (objetivo h₅ ht hc).mpr (Bandas.desdeMediaFirmada hu)

theorem segundo (h₅ : PendienteB5) (ht : Caras.Identidades) (hf : Franja.Condicion)
    (hu : Bandas.MediaFirmada) : ObjetivoFinal :=
  desdeMedia h₅ (Caras.deIdentidades ht) (Or.inr hf) hu

end
end ReinasC2Radios
