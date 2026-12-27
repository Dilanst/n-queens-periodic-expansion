import ReinasEnlace.General
import ReinasEnlace.Uno
import ReinasEnlace.Dos
import ReinasEnlace.Tres
import ReinasEnlace.Filas

namespace ReinasEnlace.Fila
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

/-- Queda un entero axial y otro que conserva las cancelaciones entre
las contribuciones de uno y de tres sitios. -/
def balanceEntero : ℤ :=
  (3888:ℤ) * (Uno.cuenta Uno.sinEje : ℤ) + (Tres.cantidad (4,0):ℤ)
    - 12*(Tres.cantidad (3,1):ℤ) + 108*(Tres.cantidad (2,2):ℤ)
    - 648*(Tres.cantidad (1,3):ℤ) + 12*(Tres.cantidad (3,0):ℤ)

def Pruebas : Prop := Uno.cuenta Uno.conEje = 27 ∧ balanceEntero = 303264

theorem suma (t z : ℂ) :
    Triple.valor (Triple.modelo t z) z =
      (((Uno.cuenta Uno.conEje : ℂ)/3-5)*(t+z)+((balanceEntero:ℂ)/11664-25)*z)*z^2 := by
  rw [Triple.valor,Uno.recuento,Dos.dos,Tres.cuenta _ Tres.clasifica,balanceEntero]
  norm_num [Tres.clases,Tres.peso,Nat.factorial] <;> ring

theorem exactas : Pruebas ↔
    ∀ t z : ℂ, Triple.valor (Triple.modelo t z) z = (4*t+5*z)*z^2 := by
  constructor
  · rintro ⟨h₁,h₂⟩ t z
    rw [suma,h₁,h₂]
    push_cast
    ring
  intro h
  have h₀ := h (-1) 1
  have h₁ := h 0 1
  rw [suma] at h₀ h₁
  have ht : (Uno.cuenta Uno.conEje:ℂ) = 27 := by linear_combination 3*h₁ - 3*h₀
  have hs : (balanceEntero:ℂ) = 303264 := by linear_combination 11664*h₀
  exact ⟨by exact_mod_cast ht,by exact_mod_cast hs⟩

theorem porClases (h₁ : Uno.cuenta Uno.conEje = 27 ∧ Uno.cuenta Uno.sinEje = 54)
    (h₃ : ∀ p ∈ Tres.clases, Tres.cantidad p = Tres.pedidos p) : Pruebas := by
  apply exactas.mpr
  intro t z
  rw [Triple.valor,Uno.criterio.mpr h₁,Dos.dos,Tres.cierre _ h₃]
  ring

theorem rama (h : Pruebas) : ReinasTriple.Fila.queda Y ↔ General.resto Y := by
  rw [General.rama]
  exact ⟨And.right,fun hr => ⟨fun hn =>
    (ReinasTriple.Fila.inventario Y hn).mp (Triple.desdeUniversal Y hn (exactas.mp h)),hr⟩⟩

def Resto : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      General.resto Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, General.resto (Z.hija d hd)

theorem transferencia (h : Pruebas) : ReinasFisica.Cierre.B5 ↔ Resto := by
  rw [ReinasTriple.Fila.transferencia]
  simp only [ReinasTriple.Fila.Resto,Resto,rama (h:=h)]

end
end ReinasEnlace.Fila

namespace ReinasEnlace
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas Filter Topology

theorem tasas (ht : Fila.Pruebas) (hg : Fila.Resto) (hb : Corte.DosCotas) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia ((Fila.transferencia ht).mpr hg) (Corte.transferencia hb)

end ReinasEnlace
