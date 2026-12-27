import ReinasRamas.Pares
import ReinasRamas.Margenes
import ReinasRamas.Primera

namespace ReinasRamas.Balance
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
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


/-- En cada rama real las dos lecturas pedidas por Prueba.dos dependen sólo
    de la contracción de márgenes y de las intersecciones con exceso. -/
theorem dosFisicas (Y : DatosRama n s J p b B K r D L R C w) :
    let u := dx (viva L Y.x) 0
    let S := Pares.cuadrado (catalogo n D) L R u
    let X := Pares.sobrante (catalogo n D) L u
    let c := (((2*r)^2:ℝ):ℂ)/2
    pares Y 2 1 / 2 + 2*pares Y 2 2 = c*(2*X-S) ∧
    -(pares Y 2 1 / 2 + pares Y 2 2) = -c*X := by
  obtain ⟨h₂,h₁⟩ := Pares.conjunto (u:=dx (viva L Y.x) 0) Y.H
    (fun a ha => noVacioCatalogo n D a (mem_filter.mp ha).1)
    (fun _ ha => Margenes.unEje Y ha) (fun _ ha => Margenes.sola Y ha)
    (fun _ hi => Margenes.derivada Y hi)
  simp only [pares,conflictos,h₁,h₂,Complex.real_smul]
  constructor <;> ring

end
end ReinasRamas.Balance
