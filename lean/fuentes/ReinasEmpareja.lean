import ReinasEmpareja.DosSitios
import ReinasEmpareja.Pareja
import ReinasEmpareja.Uniforme
import ReinasEmpareja.Umbral
import ReinasEmpareja.Polimeros
namespace ReinasEmpareja.Cierre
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

open ReinasCoste (sumasFinitas)

def vacioDos (M : Motor s K) :=
  (s:ℂ) * ∑ j ∈ range (5+1),
    DosSitios.reducida M.etiquetas (sumasFinitas j M.T).1.choose

def marcaDos (M : Motor s K) :=
  (s:ℂ) * ∑ j ∈ range 5,
    DosSitios.reducida M.etiquetas (sumasFinitas (j+1) M.T).2.choose

theorem filtro (Y : DatosRama n s J p b B K r D L R C w) :
    Pareja.redesU (motor Y) = vacioDos (motor Y) ∧
    Pareja.redesV (motor Y) = marcaDos (motor Y) := by
  constructor
  · unfold Pareja.redesU vacioDos
    refine congrArg (fun z : ℂ => (s:ℂ)*z) (sum_congr rfl ?_)
    exact fun j _ => (DosSitios.ambas (Vacio.sinVuelta Y) j).1
  · unfold Pareja.redesV marcaDos
    refine congrArg (fun z : ℂ => (s:ℂ)*z) (sum_congr rfl ?_)
    exact fun j _ => (DosSitios.ambas (Vacio.sinVuelta Y) (j+1)).2

def contactosDos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := dx (viva L Y.x) 0
  let c := (((2*r)^2:ℝ):ℂ)/2
  vacioDos (motor Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoVacio ∧
  marcaDos (motor Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoMarca

theorem contactos (Y : DatosRama n s J p b B K r D L R C w) (h : 2 ≤ ordenInsercion J n) :
    Bloque.dos Y ↔ contactosDos Y := by
  rw [Pareja.equivalente Y h]
  dsimp only [Pareja.contactos,contactosDos]
  rw [(filtro Y).1,(filtro Y).2]

/-- Correspondencia reducida. El término de una inserción con un campo
y los ciclos de (2,1) ya se calculan en la rama, sin hipótesis sobre redes. -/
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
  rw [← Bloque.equivalencia]
  constructor
  · rintro ⟨hl,hd,hp,hm⟩
    exact ⟨hl,fun hg hn => (contactos Y hn).mpr (hd hg hn),hp,hm⟩
  · rintro ⟨hl,hd,hp,hm⟩
    exact ⟨hl,fun hg hn => (contactos Y hn).mp (hd hg hn),hp,hm⟩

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

theorem transferencia (filas : B5) (hojas : Umbral.B6) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasRamas.Cierre.transferencia (reduce.mp filas) (Umbral.construye hojas)

end
end ReinasEmpareja.Cierre
