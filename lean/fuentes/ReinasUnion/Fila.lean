import ReinasUnion.Identidad
import ReinasUnion.Lineal
import ReinasUnion.Vacio

namespace ReinasUnion.Fila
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
set_option maxHeartbeats 3400000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


theorem sinSitios (hN : 0 < ordenInsercion J n) {g : ℕ} (hg : 2 ≤ g) (l : ℕ) :
    lee (serieU (motor Y) l) 1 g = 0 := by
  rw [Lineal.ordinaria Y hg l]
  simp only [Vacio.sinRedes Y hN,sum_const_zero,mul_zero]

def LinealV : Prop :=
  let M := motor Y
  0 < ordenInsercion J n → ∀ g ∈ Icc 2 (gradoAux (ordenInsercion J n) J),
    (s:ℂ)^g * ∑ j ∈ range (1+3*g), redes M.X (grados (fichasRed M.etiquetas))
      ((sumasFinitas (j+1) M.T).2.choose.filter fun d => d.q = 0) 1 g = 0

theorem lineales : Identidad.Lineales Y ↔ LinealV Y := by
  constructor
  · intro h hn g hg
    exact (Lineal.marcada Y g (1+3*g)).symm.trans (h hn g hg).2
  intro h hn g hg
  refine ⟨?_,(Lineal.marcada Y g (1+3*g)).trans (h hn g hg)⟩
  unfold Identidad.ordinaria
  rw [Nat.zero_add,sinSitios Y hn (mem_Icc.mp hg).1,mul_zero]

def rama : Prop := Identidad.Leyes Y ∧ LinealV Y

theorem criterio : General.resto Y ↔ rama Y := by
  rw [Identidad.criterio,lineales,rama]

def Pendiente : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)

theorem transferencia : ReinasFisica.Cierre.B5 ↔ Pendiente := by
  rw [ReinasRealiza.Cuentas.reduccion]
  simp only [ReinasEnlace.Fila.Resto,Pendiente,criterio]

end
end ReinasUnion.Fila
