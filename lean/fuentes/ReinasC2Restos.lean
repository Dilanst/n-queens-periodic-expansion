import ReinasC2Restos.Centro
import ReinasC2Restos.Restos
import ReinasC2Restos.Llegada

/-! Artículo 6. Transferencia a c₂ con las mismas inserciones y hojas físicas. -/
namespace ReinasC2Restos
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasC2Cierre.Inserciones (ordinarios primera ramaHija)
open Raiz ReinasC2Fisica.Hijas
open ReinasFibras.Insercion ReinasFibras.Tubo
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


namespace Doble
open Centro
variable {m : ℕ} (X : DatosRama n s J p b B K r D L R C (ReinasRefina.via n m D))

def contrae (k x y : ℕ) (g : At → ℂ) : ℂ :=
  ((∑ e ∈ sitios n D L, amplitud X k e * medio L R C g e) +
   ∑ i ∈ R, ∑ j ∈ C, producto X k i j x y * medio L R C g {i,j}) / (s:ℂ)^2

theorem unPaso (hh : Ejes n D L R C) {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C)
    (k : ℕ) (g : At → ℂ) :
    contrae X k x y g = ∑ e ∈ activos n D L, amplitud X k e * g e := by
  have hs : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.hs.ne'
  rw [contrae,← retira X hh k g hx hy,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]

theorem conjunta (hh : Ejes n D L R C) {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C)
    (k i : ℕ) (G : At → At → ℂ) :
    ReinasC2Fisica.Hijas.dos n D L R C x y (amplitud X k) (amplitud X i) G =
      contrae X k x y (fun e => contrae X i x y (G e)) := by
  rw [← dosIgual X hx hy]
  simp only [unPaso X hh hx hy,Red.proyecta,mul_sum]

def evaluacion (x y : ℕ) (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) :=
  Triangulo.mitad a (fun k => (((a-k-1:ℕ):ℂ)+1)⁻¹) (fun k i =>
    contrae X k x y (fun e => contrae X i x y
      (fun z => lee (G e z) (a-k-1-i) g - H e z (a-k-1-i) g)))

theorem alRecorte (hh : Ejes n D L R C) {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C)
    (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) :
    ReinasC2Fisica.Hijas.recorte X x y G H a g = evaluacion X x y G H a g := by
  simp only [ReinasC2Fisica.Hijas.recorte,evaluacion,conjunta X hh hx hy]

theorem dosCanales (hh : Ejes n D L R C) {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C)
    (a g : ℕ) (ha : a < ordenInsercion J n) :
    PowerSeries.coeff ℂ g (Restos.precioU X a) =
      evaluacion X x y (Pares.ordinaria X) (ordinarios X a g) a g ∧
    PowerSeries.coeff ℂ g (Restos.precioV X a) =
      evaluacion X x y (Pares.marcada X) (Red.podadoV X a g) a g := by
  rw [← Restos.residuoU X a g ha,← Restos.residuoV X a g,
    ReinasC2Fisica.Hijas.ordinario X hx hy,ReinasC2Fisica.Hijas.marcado X hx hy,
    alRecorte X hh hx hy,alRecorte X hh hx hy]
  exact ⟨rfl,rfl⟩

end Doble

open ReinasFirmada (TieneTubo)
def hija : Prop :=
    (1 < ordenInsercion J n →
      ReinasC2Fisica.Ventana.primera Y (gradoAux (ordenInsercion J n) J)) ∧
    Restos.dosRestos Y

theorem hijaIff : ReinasC2Fisica.hija Y ↔ hija Y := by
  unfold ReinasC2Fisica.hija hija
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨x,hx,y,hy,hh⟩
    exact (Restos.hojasIff Y hx hy).mp hh
  intro h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by rw [Y.H.nr]; exact Y.hs)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < C.card by rw [Y.H.nc]; exact Y.hs)
  exact ⟨x,hx,y,hy,(Restos.hojasIff Y hx hy).mpr h⟩

variable (Z : MotoresFila n s j J p b B K r L)

def padre : Prop :=
    (1 < ordenInsercion J n → ReinasC2Fisica.Ventana.primera Z.padre (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Centro.cruz Z.padre (fun e z => lee (Pares.ordinaria Z.padre e z) (a-1) g -
         ordinarios Z.padre a g e z (a-1) g) = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Centro.cruz Z.padre (fun e z => lee (Pares.marcada Z.padre e z) (a-1) g -
         Red.podadoV Z.padre a g e z (a-1) g) = 0)

theorem padreIff (h : TieneTubo Z A) : ReinasC2Fisica.padre Z ↔ padre Z := by
  simp only [ReinasC2Fisica.padre,padre,Centro.padreContraste Z h]

def Inserciones : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      padre Z ∧ ∀ d, ∀ hd : d ∈ opciones n L j, hija (Z.hija d hd)

theorem insercionesIff : ReinasC2Fisica.condicion ↔ Inserciones := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
    obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
    exact ⟨(padreIff Z hZ).mp hp,fun d hd => (hijaIff _).mp (hh d hd)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
  obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
  exact ⟨(padreIff Z hZ).mpr hp,fun d hd => (hijaIff _).mpr (hh d hd)⟩

open Topology ReinasC2Articulo ReinasPuente ReinasPaso ReinasAnaliticas ReinasMomentos

theorem segundo (hi : Inserciones) (ha : Llegada) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos ReinasFila.Fisico.predictorCanonico (ReinasC2Cierre.Primera.valorUno+u) (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasC2Fisica.segundo (insercionesIff.mpr hi) (alAncla ha)

end
end ReinasC2Restos
