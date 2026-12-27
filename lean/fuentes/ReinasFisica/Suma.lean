import ReinasFisica.Peso
import ReinasFisica.Ordinarios
import ReinasFisica.UnSitio

namespace ReinasFisica.Cierre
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



open ReinasRetorno.Cierre (precio ordinario)

theorem objetivoPorPar (Y : DatosRama n s J p b B K r D L R C w)
    {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n D) L)
    (he : e ∈ fibrasFila (catalogo n D) L) :
    Peso.localPar R C (a ∩ e) = if (a ∩ e).card = 4 then -1 else 0 := by
  rcases Ordinarios.ejes Y with ⟨hr,hc⟩|⟨hc,hr⟩
  · rw [hr,hc]
    exact Peso.precio ha he
  rw [Peso.invierte,hr,hc]
  exact Peso.precio ha he

theorem precioSobreDiagonal (Y : DatosRama n s J p b B K r D L R C w) :
    precio Y = -Ordinarios.diagonal Y := by
  rw [Peso.porAtomos,Ordinarios.porInterseccion]
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [objetivoPorPar Y ha he, Ordinarios.unCruce ha he]
  split <;> ring

def residuo (n s : ℕ) (L R C a e : Finset ℕ) :=
  UnSitio.contacto n s L R C a (a ∩ e) +
    if (a ∩ e).card = 4 then Ordinarios.constante + 1 else 0

def diferencia (Y : DatosRama n s J p b B K r D L R C w) :=
  let I := fibrasFila (catalogo n D) L
  let u := ReinasRetorno.Marca.masas Y
  ∑ a ∈ I, ∑ e ∈ I, residuo n s L R C a e * u a * u e

theorem porPares (Y : DatosRama n s J p b B K r D L R C w) (hn : 0 < ordenInsercion J n) :
    ordinario Y - ((2*r:ℝ):ℂ)^2 * precio Y = ((2*r:ℝ):ℂ)^2 * diferencia Y := by
  dsimp only [ReinasRetorno.Cierre.ordinario]
  rw [mul_add,UnSitio.fisica Y hn,Ordinarios.fisica Y hn,←mul_add,←mul_sub]
  refine congrArg (fun v : ℂ => ((2*r:ℝ):ℂ)^2 * v) ?_
  rw [UnSitio.porInterseccion,Ordinarios.porPares,Peso.porAtomos]
  dsimp only [diferencia]
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [objetivoPorPar Y ha he,residuo]
  split <;> ring

theorem descarga (n s : ℕ) (L R C a e : Finset ℕ) (h : (a ∩ e).card ≤ 1) :
    residuo n s L R C a e = 0 := by
  rw [residuo,UnSitio.contactoNulo _ _ _ _ _ _ h,if_neg (by omega),add_zero]

theorem sinCasilla (n s : ℕ) (L R C a e : Finset ℕ) (h : a.card < 4) :
    residuo n s L R C a e = 0 := by
  have ht := (card_le_card (inter_subset_left : a ∩ e ⊆ a)).trans_lt h
  rw [residuo,UnSitio.contactoCasilla _ _ _ _ _ _ _ h.ne,if_neg ht.ne,add_zero]

theorem basta (Y : DatosRama n s J p b B K r D L R C w) (hn : 0 < ordenInsercion J n)
    (prueba : ∀ a ∈ fibrasFila (catalogo n D) L, ∀ e ∈ fibrasFila (catalogo n D) L,
      a.card = 4 → 2 ≤ (a ∩ e).card → residuo n s L R C a e = 0) :
    ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y := by
  rw [←sub_eq_zero,porPares Y hn]
  refine mul_eq_zero.mpr (.inr ?_)
  refine sum_eq_zero fun a ha => sum_eq_zero fun e he => ?_
  have h : residuo n s L R C a e = 0 := by
    rcases (Ordinarios.hastaCuatro ha).eq_or_lt with h|h
    · by_cases hz : (a ∩ e).card ≤ 1
      · exact descarga _ _ _ _ _ _ _ hz
      exact prueba a ha e he h (by omega)
    exact sinCasilla _ _ _ _ _ _ _ h
  rw [h,zero_mul,zero_mul]


/-- Las cuatro clases con un sitio y las siete clases con dos se guardan
por separado. El lema no presupone la anulación del precio combinado. -/
def valorDos : ℂ :=
  1/2*(2*3*(3/4)+2*(-1/4)-2*(3/4)) - 1/6*2*2*3*(3/4) +
  1/6*2*6*2*(1/4) - 1/8*2*12*(3/4)*(3-1) +
  1/36*2*6^2*(-1/4)*(-2+1) + 1/6*2*3*(3/4) + 1/36*2*6*3*(3/4)*(3-1)

def valorUno (k : ℕ) : ℂ :=
  if k = 4 then (-1/4+3/2-3/4) + 4*(3/4-1/2-3/8) else 0

theorem pagos : valorDos = -1 ∧ ∀ k, valorUno k = 0 := by
  constructor
  · norm_num [valorDos]
  intro k
  unfold valorUno
  split <;> norm_num

theorem recuento (Y : DatosRama n s J p b B K r D L R C w) (hn : 0 < ordenInsercion J n)
    (dos : Ordinarios.constante = valorDos)
    (uno : ∀ a ∈ fibrasFila (catalogo n D) L, ∀ e ∈ fibrasFila (catalogo n D) L,
      a.card = 4 → 2 ≤ (a ∩ e).card →
      UnSitio.contacto n s L R C a (a ∩ e) = valorUno (a ∩ e).card) :
    ordinario Y = ((2*r:ℝ):ℂ)^2 * precio Y := by
  apply basta Y hn
  intro a ha e he h₁ h₂
  rw [residuo,uno a ha e he h₁ h₂,pagos.2,dos,pagos.1,neg_add_cancel,ite_self,add_zero]

def contactosDos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := ReinasRetorno.Marca.masas Y
  ((2*r:ℝ):ℂ)^2 * diferencia Y = 0 ∧
  ((2*r:ℝ):ℂ)^2 * ((s:ℂ) * (ReinasRetorno.Marca.ordinarios Y - ReinasRetorno.Marca.cruces Y) +
    Pares.sobrante (catalogo n D) L u / 2) = 0

theorem anterior (Y : DatosRama n s J p b B K r D L R C w) (hn : 2 ≤ ordenInsercion J n) :
    contactosDos Y ↔ ReinasRetorno.Cierre.contactosDos Y := by
  exact and_congr ((congrArg (fun v : ℂ => v = 0) (porPares Y (by omega)).symm).to_iff.trans sub_eq_zero) Iff.rfl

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
  rw [← ReinasRetorno.Cierre.rama]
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
end ReinasFisica.Cierre
