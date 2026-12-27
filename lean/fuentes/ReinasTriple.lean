import ReinasTriple.Puertos
import ReinasTriple.Casilla
import ReinasTriple.Catalogo
import ReinasTriple.Hoja
import ReinasTriple.Malla

namespace ReinasTriple.Fila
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

def casillas :=
  ReinasTriple.Sitio.fisica n (fibrasFila (catalogo n D) L) (dx (viva L Y.x) 0)

def tabla (t w : ℂ) : ℂ :=
  let T := ReinasTriple.Puertos.torre
  let W := ReinasTriple.Puertos.reina
  (ReinasTriple.Puertos.suma T T T : ℂ)*t^3 +
  ((ReinasTriple.Puertos.suma T T W : ℂ) + ReinasTriple.Puertos.suma T W T + ReinasTriple.Puertos.suma W T T)*t^2*w +
  ((ReinasTriple.Puertos.suma T W W : ℂ) + ReinasTriple.Puertos.suma W T W + ReinasTriple.Puertos.suma W W T)*t*w^2 +
  (ReinasTriple.Puertos.suma W W W : ℂ)*w^3

theorem tablaLocal (t w : ℂ) : tabla t w = ReinasTriple.Sitio.pol t w := by
  simp only [tabla,ReinasTriple.Puertos.sinReina,ReinasTriple.Puertos.una.1,ReinasTriple.Puertos.una.2.1,ReinasTriple.Puertos.una.2.2,
    ReinasTriple.Puertos.dos.1,ReinasTriple.Puertos.dos.2.1,ReinasTriple.Puertos.dos.2.2,ReinasTriple.Puertos.tres,ReinasTriple.Sitio.pol]
  push_cast
  ring

def puertos :=
  let I := fibrasFila (catalogo n D) L
  let u := dx (viva L Y.x) 0
  ∑ p : Fin n × Fin n,
    tabla (ReinasTriple.Sitio.peso I u (ReinasTriple.Casilla.torre p)) (ReinasTriple.Sitio.peso I u (ReinasTriple.Casilla.reina p))

theorem porPuertos : puertos Y = casillas Y := by
  simp only [puertos,casillas,ReinasTriple.Sitio.fisica,tablaLocal]

theorem contrae :
    2 * ReinasTriple.Fisico.objetivo Y - 6 * ReinasTriple.Catalogo.pares Y + ReinasTriple.Catalogo.cubica Y = casillas Y := by
  rw [ReinasTriple.Catalogo.triangulo]
  let u := dx (viva L Y.x) 0
  let v := ReinasTriple.Fisico.v (viva L Y.x)
  have h := ReinasTriple.Suma.localizaFisica u v (U:=catalogo n D) (L:=L)
    (fun _ hi => Margenes.derivada Y hi)
  exact h.trans (ReinasTriple.Sitio.total u)

theorem triple (h : 3 ≤ ordenInsercion J n) :
    LocalU (motor Y) (fondoW (pares Y)) 2 0 ↔ casillas Y = 6 * ReinasTriple.Catalogo.finitos Y := by
  rw [ReinasTriple.Fisico.tres,ReinasTriple.Catalogo.motor Y h,ReinasTriple.Catalogo.escala Y (by omega),← mul_add,
    mul_left_comm (3:ℂ)]
  have hr := Y.e.positiva
  have hz : ((2*r:ℝ):ℂ)^3 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  constructor
  · intro hh
    have he := mul_left_cancel₀ hz hh
    linear_combination 2 * he - contrae Y
  · intro hh
    apply congrArg (fun z : ℂ => ((2*r:ℝ):ℂ)^3 * z)
    linear_combination (hh + contrae Y) / 2

theorem inventario (h : 3 ≤ ordenInsercion J n) :
    LocalU (motor Y) (fondoW (pares Y)) 2 0 ↔ puertos Y = 6 * ReinasTriple.Catalogo.finitos Y := by
  rw [porPuertos,triple Y h]

def queda :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (3 ≤ N → puertos Y = 6 * ReinasTriple.Catalogo.finitos Y) ∧
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → (a ≠ 1 ∨ g ≠ 0) → (a ≠ 2 ∨ g ≠ 0) → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)

theorem rama : ReinasSaldo.Fila.queda Y ↔ queda Y := by
  dsimp only [ReinasSaldo.Fila.queda,queda]
  constructor
  · rintro ⟨hu,hp,hv⟩
    refine ⟨?_,fun a ha g hg hne hpos h _ => hu a ha g hg hne hpos h,hp,hv⟩
    intro h
    exact (inventario Y h).mp (hu 2 h 0 (Nat.zero_le _) (by decide) (by decide) (by decide))
  · rintro ⟨ht,hu,hp,hv⟩
    refine ⟨?_,hp,hv⟩
    intro a ha g hg hne hpos h
    by_cases h' : a ≠ 2 ∨ g ≠ 0
    · exact hu a ha g hg hne hpos h h'
    push_neg at h'
    obtain ⟨rfl,rfl⟩ := h'
    exact (inventario Y ha).mpr (ht ha)

def Resto : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      queda Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, queda (Z.hija d hd)

theorem transferencia : ReinasFisica.Cierre.B5 ↔ Resto := by
  rw [ReinasSaldo.Fila.transferencia]
  simp only [ReinasSaldo.Fila.Resto,Resto,rama]

end
end ReinasTriple.Fila

namespace ReinasTriple
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas Filter Topology

theorem tasas (h5 : Fila.Resto) (ha : ReinasTriple.Hoja.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Fila.transferencia.mpr h5) (ReinasTriple.Hoja.transferencia ha)

theorem objetivo (h5 : Fila.Resto) (ha : ReinasTriple.Hoja.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b) :=
  (ReinasFisica.Cierre.objetivo (Fila.transferencia.mpr h5) (ReinasTriple.Hoja.transferencia ha)).trans
    ReinasTriple.Malla.reduce

end ReinasTriple

