import ReinasEnlace
import ReinasRealiza.Perfiles
import ReinasRealiza.Libres
import ReinasRealiza.Ancla
import ReinasRealiza.Inversa

namespace ReinasRealiza.Cuentas
open ReinasEnlace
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

theorem uno :
    Uno.cuenta Uno.conEje = 27 ∧ Uno.cuenta Uno.sinEje = 54 := by
  constructor
  · rw [Uno.cuenta,Libres.conEje,Ancla.conEje]
  · rw [Uno.cuenta,Libres.sinEje,Ancla.sinEje]

theorem tres (p : ℕ × ℕ) (hp : p ∈ Tres.clases) :
    Tres.cantidad p = Tres.pedidos p :=
  Perfiles.exacta p hp (Inversa.exacta p).ge

theorem pruebas : ReinasEnlace.Fila.Pruebas :=
  ReinasEnlace.Fila.porClases uno tres

theorem saldo : ReinasEnlace.Fila.balanceEntero = 303264 := pruebas.2

theorem universal (t z : ℂ) : ReinasEnlace.Triple.valor (ReinasEnlace.Triple.modelo t z) z =
    (4*t+5*z)*z^2 := ReinasEnlace.Fila.exactas.mp pruebas t z

theorem inventario (h : 3 ≤ ordenInsercion J n) :
    ReinasTriple.Fila.puertos Y = 6 * ReinasTriple.Catalogo.finitos Y :=
  (ReinasTriple.Fila.inventario Y h).mp (ReinasEnlace.Triple.desdeUniversal Y h universal)

theorem rama : ReinasTriple.Fila.queda Y ↔ General.resto Y :=
  ReinasEnlace.Fila.rama Y pruebas

theorem reduccion : ReinasFisica.Cierre.B5 ↔ ReinasEnlace.Fila.Resto :=
  ReinasEnlace.Fila.transferencia pruebas

end
end ReinasRealiza.Cuentas
