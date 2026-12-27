import ReinasRetorno.Regreso
import ReinasRetorno.Paralelo
import Mathlib.Tactic.LinearCombination

/-! B5 en el corte de orden dos. Las igualdades en las dos entradas
de contactosDos son identidades físicas antes de pasar a normas. -/
namespace ReinasRetorno.Cierre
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
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}

variable {γ A : ℝ}


open ReinasRamas

open Balance (motor pares)


open ReinasFirmada.Cierre ReinasMetas

/-- Tras la contracción de las paralelas y del retorno sin sitio,
la única comparación del vacío que queda en este sector usa los
ordinarios de una y dos posiciones. -/
def ordinario (Y : DatosRama n s J p b B K r D L R C w) :=
  let E := (motor Y).etiquetas
  (s:ℂ) * (ReinasTerna.Vuelta.ordinarios E 1 + ReinasTerna.Vuelta.ordinarios E 2)

def precio (Y : DatosRama n s J p b B K r D L R C w) :=
  Pares.sobrante (catalogo n D) L (Marca.masas Y) -
    (3/4:ℂ)*Regreso.lazo Y + Regreso.rejilla Y / 2

theorem paralelas (Y : DatosRama n s J p b B K r D L R C w) :
    (s:ℂ) * Resta.lineas Y = -(((2*r:ℝ):ℂ)^2) / 2 * Regreso.rejilla Y := by
  rw [Paralelo.reducida]
  exact congrArg (fun x : ℂ => -(((2*r:ℝ):ℂ)^2) / 2 * x) (Regreso.bloque Y)

theorem vacio (Y : DatosRama n s J p b B K r D L R C w) :
    let W := catalogo n D
    let c := (((2*r)^2:ℝ):ℂ)/2
    ReinasTerna.Vuelta.vacio Y = c * Cuadrado.suma W L R C (Marca.masas Y) Cuadrado.pesoVacio ↔
    ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y := by
  intro W c
  have ht := (Cuadrado.normaliza Y.H (Marca.masas Y)).1
  dsimp only [W,c,ReinasTerna.Vuelta.vacio,precio,ordinario]
  rw [ht,Complex.ofReal_pow,mul_add (s:ℂ),paralelas]
  rw [mul_add (s:ℂ),mul_add (s:ℂ),Regreso.regreso]
  constructor <;> intro h <;> linear_combination h

def contactosDos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := Marca.masas Y
  ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y ∧
  ((2*r:ℝ):ℂ)^2 * ((s:ℂ) * (Marca.ordinarios Y - Marca.cruces Y) +
    Pares.sobrante (catalogo n D) L u / 2) = 0

theorem anterior (Y : DatosRama n s J p b B K r D L R C w) (hn : 2 ≤ ordenInsercion J n) :
    contactosDos Y ↔ ReinasTerna.Cierre.contactosDos Y := by
  refine and_congr (vacio Y).symm ?_
  exact (Marca.objetivo Y).symm.trans
    (congrArg (fun x : ℂ => x =
      (((2*r)^2:ℝ):ℂ)/2 * Cuadrado.suma (catalogo n D) L R C (Marca.masas Y)
        Cuadrado.pesoMarca) (Marca.fisica Y hn).symm).to_iff

def correspondencia (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → 2 ≤ N → contactosDos Y) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)


theorem rama (Y : DatosRama n s J p b B K r D L R C w) :
    correspondencia Y ↔ Balance.Local Y := by
  rw [← ReinasTerna.Cierre.rama]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mp (h₂ hg hn),h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mpr (h₂ hg hn),h₃,h₄⟩

def B5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      correspondencia Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, correspondencia (Z.hija d hd)

theorem reduce : B5 ↔ ReinasRamas.Paso.Cataloga := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mp h₁,fun d hd => (rama _).mp (h₂ d hd)⟩
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mpr h₁,fun d hd => (rama _).mpr (h₂ d hd)⟩


end
end ReinasRetorno.Cierre
