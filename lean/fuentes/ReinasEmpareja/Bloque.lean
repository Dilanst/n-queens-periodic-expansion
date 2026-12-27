import ReinasEmpareja.Axial
import ReinasEmpareja.Traza
import ReinasEmpareja.Vacio
namespace ReinasEmpareja.Bloque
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

theorem sinTerminos {ι : Type} (S A E : Finset IdLinea) (t ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : IdLinea → IdLinea → ι → ℂ → ℂ) (h : N = 0) :
    ciclosTraza S (tramosTorres A E t)
      (show GradosH (hPaq ρ N I Y) from fun _ _ q => q.1) N 1 1 = 0 := by
  subst N
  simp only [ciclosTraza,porGrados,serieTrazas,unePaq,sum_filter,sum_sigma,sum_range_zero]

theorem fisico (Y : DatosRama n s J p b B K r D L R C w) :
    (Balance.motor Y).ciclos 1 1 = 0 := by
  change ciclosTraza (soporte n L) (tramosTorres (soporte n R) (soporte n C) (s:ℝ))
    (show GradosH (hPaq (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) from fun _ _ q => q.1)
    (ordenInsercion J n) 1 1 = 0
  by_cases h : 0 < ordenInsercion J n
  · exact (Traza.corta _ _ _ _ _ _ _ _ h).trans (Axial.trazaFisica Y (2*r) (s:ℝ))
  exact sinTerminos _ _ _ _ _ _ _ _ (Nat.eq_zero_of_not_pos h)

/-- Cualquier corte del catálogo. Ambas lecturas se toman en la misma rama. -/
theorem uno (Y : DatosRama n s J p b B K r D L R C w) (l : ℕ) :
    lee (serieU (Balance.motor Y) l) 1 1 = 0 ∧ lee (serieV (Balance.motor Y) l) 1 1 = 0 := by
  rw [Vacio.lineal, fisico, mul_zero]
  exact ⟨rfl,Vacio.marcada Y l⟩

open Balance (motor pares)

def dos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := dx (viva L Y.x) 0
  let S := Pares.cuadrado (catalogo n D) L R u
  let X := Pares.sobrante (catalogo n D) L u
  let c := (((2*r)^2:ℝ):ℂ)/2
  lee (serieU (motor Y) 5) 2 1 = c*(2*X-S) ∧
  lee (serieV (motor Y) 5) 2 1 = -c*X

def faltan (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → 2 ≤ N → dos Y) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)

theorem equivalencia (Y : DatosRama n s J p b B K r D L R C w) :
    faltan Y ↔ Balance.Local Y := by
  obtain ⟨hx,hy⟩ := Balance.dosFisicas Y
  constructor
  · rintro ⟨hl,hd,hp,hm⟩
    refine ⟨hl,fun _ _ => uno Y 4,fun hg hn => ?_,hp,hm⟩
    exact ⟨(hd hg hn).1.trans hx.symm,(hd hg hn).2.trans hy.symm⟩
  · intro H
    exact ⟨H.libre,fun hg hn => ⟨(H.dos hg hn).1.trans hx,(H.dos hg hn).2.trans hy⟩,H.mas,H.marcada⟩

def Pendiente : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      faltan Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, faltan (Z.hija d hd)

theorem cataloga (h : Pendiente) : ReinasRamas.Paso.Cataloga := by
  intro n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
  obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
  exact ⟨(equivalencia _).mp h₁,fun d hd => (equivalencia _).mp (h₂ d hd)⟩

theorem transferencia (h : Pendiente) : FilaCuarta 3 :=
  ReinasRamas.Paso.transferencia (cataloga h)

end
end ReinasEmpareja.Bloque
