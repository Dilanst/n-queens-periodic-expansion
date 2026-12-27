import ReinasEmpareja.Bloque
import ReinasEmpareja.Segunda
import ReinasEmpareja.Cuadrado
import ReinasEmpareja.DobleTraza
namespace ReinasEmpareja.Pareja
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


open ReinasRamas
abbrev IdLinea := ReinasExtraccion.Linea

open ReinasCoste (sumasFinitas)

def redesU (M : Motor s K) :=
  (s:ℂ) * ∑ j ∈ range (5+1),
    redes M.X (ordenes M) (sumasFinitas j M.T).1.choose 2 1

def redesV (M : Motor s K) :=
  (s:ℂ) * ∑ j ∈ range 5,
    redes M.X (ordenes M) (sumasFinitas (j+1) M.T).2.choose 2 1

theorem separa (M : Motor s K) :
    lee (serieU M 5) 2 1 = redesU M + (s:ℂ)*M.ciclos 2 1 ∧
    lee (serieV M 5) 2 1 = redesV M := by
  simp only [serieU,serieV,leeDilata,pow_one,ReinasUnica.tot,ReinasUnica.pos,
    leeFin,leeDos,sinMarca,conMarca,redesU,redesV,sum_add_distrib]
  simp [mul_add]

def contactos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := dx (viva L Y.x) 0
  let c := (((2*r)^2:ℝ):ℂ)/2
  redesU (Balance.motor Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoVacio ∧
  redesV (Balance.motor Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoMarca

theorem trazaFisica (Y : DatosRama n s J p b B K r D L R C w)
    (h : 2 ≤ ordenInsercion J n) :
    (s:ℂ) * (Balance.motor Y).ciclos 2 1 =
      -((((2*r)^2:ℝ):ℂ)/2) * Pares.cuadrado (catalogo n D) L R (dx (viva L Y.x) 0) := by
  change (s:ℂ) * ciclosTraza (soporte n L) (tramosTorres (soporte n R) (soporte n C) (s:ℝ))
    (show GradosH (hPaq (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) from fun _ _ q => q.1)
    (ordenInsercion J n) 2 1 = _
  rw [cortaCiclos _ _ _ _ 2 1 h,sumaDeCiclos,sum_range_succ,sum_range_one,
    DobleTraza.lineal _ _ _ _ _ _ _ _ h,Segunda.margenes Y,zero_add,
    DobleTraza.dos _ _ _ _ _ _ _ _ h,mul_left_comm,Complex.ofReal_pow]
  exact congrArg (fun z => -(((2*r:ℝ):ℂ)^2/2)*z) (Cuadrado.fisico Y)

theorem equivalente (Y : DatosRama n s J p b B K r D L R C w)
    (h : 2 ≤ ordenInsercion J n) :
    Bloque.dos Y ↔ contactos Y := by
  obtain ⟨hu,hv⟩ := separa (Balance.motor Y)
  obtain ⟨he,hf⟩ := Cuadrado.normaliza Y.H (dx (viva L Y.x) 0)
  dsimp only [Bloque.dos,contactos]
  rw [hu,hv,he,hf,trazaFisica Y h]
  constructor
  · rintro ⟨hx,hy⟩
    constructor
    · linear_combination hx
    · rw [hy,mul_neg,neg_mul]
  · rintro ⟨hx,hy⟩
    rw [hx,hy]
    constructor <;> ring

end
end ReinasEmpareja.Pareja
