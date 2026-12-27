import ReinasC2Comparacion.Acuerdo
import ReinasC2Comparacion.Catalogo
import ReinasC2Comparacion.Respuestas
import ReinasC2Comparacion.Variacion

/-! Transferencia de segundo orden. Las tres entradas pendientes figuran en el tipo. -/
namespace ReinasC2Comparacion

open ReinasC2Radios
open ReinasC2Campo.Marca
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


def entero : ℤ :=
  2592 * Catalogo.saldo 1 5 - 135 * Catalogo.saldo 2 3 -
    135 * Catalogo.saldo 2 4 + 5 * Catalogo.saldo 3 3

theorem escala : firma 2 = -7/128 ↔ entero = -45360 := by
  have he : firma 2 = (entero : ℂ) / 829440 := by
    rw [Catalogo.firmaDos]
    unfold entero
    push_cast
    ring
  rw [he, div_eq_iff (by norm_num : (829440 : ℂ) ≠ 0),
    show (-7/128:ℂ)*829440 = ((-45360:ℤ):ℂ) by norm_num]
  constructor <;> intro h <;> exact_mod_cast h

theorem dos : Componentes 2 ↔ entero = -45360 := Firma.dos.trans escala

def grafo (G : ℕ) : Prop :=
  (2 ≤ G → entero = -45360) ∧ ∀ g, 2 ≤ g → g < G →
    (abierta g : ℂ) = ∑ j ∈ range (g+2), firma j * brutoW 0 (g+1-j)

theorem grafoIff (G : ℕ) : grafo G ↔ Componentes G := by
  by_cases h : 2 ≤ G
  · rw [Firma.escalones G h]
    simp only [grafo,h,true_implies,escala]
  · constructor
    · intro _ g i j
      omega
    · intro _
      exact ⟨fun h' => (h h').elim,fun g i j => by omega⟩

def Fila : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      grafo (gradoAux (ordenInsercion J n) J) ∧
      Respuestas.Pendiente Z.padre ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, Respuestas.Pendiente (Z.hija d hd)


theorem filaIff : Fila ↔ ReinasC2Radios.PendienteB5 := by
  unfold Fila ReinasC2Radios.PendienteB5
  simp only [grafoIff,Respuestas.compensa]

def fijo := ReinasTriple.Malla.fisicas.choose_spec.choose

theorem malla (hu : Variacion.Aproxima fijo) : ReinasC2Radios.Bandas.MediaFirmada := by
  have h := ReinasTriple.Malla.fisicas.choose_spec.choose_spec
  exact Variacion.firmada h.1 h.2.2 hu

theorem segundo (hf : Fila) (h₆ : Acuerdo.Local) (hm : Variacion.Aproxima fijo) :
    ReinasFila.Fisico.ObjetivoFinal :=
  ReinasC2Soportes.segundo (filaIff.mp hf) (Acuerdo.compara.mp h₆) (malla hm)

end
end ReinasC2Comparacion
