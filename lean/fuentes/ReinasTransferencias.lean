import ReinasTransferencias.Clases
import ReinasTransferencias.Marca
import ReinasTransferencias.Llegada

/-! Los dos puntos de entrada de segundo orden. -/
namespace ReinasTransferencias.Fila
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
set_option maxHeartbeats 3400000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem coeficiente : ReinasEtiquetas.Fila.coef = -1 :=
  ReinasNudos.Cinco.criterio.mpr Clases.resto

theorem exacta (hn : 0 < ordenInsercion J n) :
    ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y :=
  (ReinasNudos.Cinco.ordinaria Y hn).mpr (Or.inl Clases.resto)

def marcada := ((2*r:ℝ):ℂ)^2 * (6 * (s:ℂ) * ReinasRetorno.Marca.ordinarios Y -
    Marca.porAncho Y 2 - Marca.porAncho Y 4) = 0

theorem criterio (hn : 2 ≤ ordenInsercion J n) : contactosDos Y ↔ marcada Y :=
  (ReinasNudos.Cinco.contacto Y hn Clases.resto).trans (Marca.criterio Y)

def queda :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → 2 ≤ N → marcada Y) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)



theorem ramaExacta : correspondencia Y ↔ queda Y := by
  dsimp only [correspondencia,queda]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (criterio Y hn).mp (h₂ hg hn),h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (criterio Y hn).mpr (h₂ hg hn),h₃,h₄⟩

def Resto : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      queda Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, queda (Z.hija d hd)


theorem transferencia : ReinasFisica.Cierre.B5 ↔ Resto := by
  simp only [ReinasFisica.Cierre.B5,Resto,ramaExacta]

end
end ReinasTransferencias.Fila


namespace ReinasTransferencias
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas

theorem tasas (h5 : Fila.Resto) (h4 : Wick.Algebraica) (ha : Llegada.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Fila.transferencia.mpr h5) (Llegada.transferencia h4 ha)

theorem objetivo (h5 : Fila.Resto) (h4 : Wick.Algebraica) (ha : Llegada.Pendiente) :
    ObjetivoFinal ↔ ReinasFibras.Cierre.Interior :=
  ReinasFisica.Cierre.objetivo (Fila.transferencia.mpr h5) (Llegada.transferencia h4 ha)

end ReinasTransferencias

