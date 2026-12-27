import ReinasLlegadaSeis.RamaPesosB

/-!
# Rama con pesos · Parte C. Valor en uno y variación entre el padre y una hija

* `rpFinal`: en el extremo, las masas de la rama son las masas equilibradas de su máscara con los pesos dados y
  `punto` vale el potencial de la máscara más la suma de los potenciales de línea del padre. Los pesos nulos no
  estorban: la fase de una línea sólo se lee en los átomos con masa.
* `rpVariacion`: el potencial de una hija supera al del padre en una cantidad acotada en todo el tubo.
* `rpSeis`: una máscara con fondo axial tiene como mucho 6n líneas.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasMetas.Exterior (Margen viva)
open ReinasDoble.Equilibrio (tamanio)
open ReinasFibras.Tubo
open ReinasFirmada (costeCalibre)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s s₀ p J : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
  {q ω : Finset ℕ → ℝ} {u : ℕ → ℝ}

/-- Masas finales de la rama. -/
def rpMasas (Y : DatosRama n s J p b B K r D L R C w) (a : Finset ℕ) : ℝ :=
  if a ∈ fibrasFila (catalogo n D) L then (Y.x a 1).re else 0

variable {Y : DatosRama n s J p b B K r D L R C w}

theorem rpMasasReales (h : Listo Y A) (hw : rpRecta w) (a : Finset ℕ) (ha : a ∈ fibrasFila (catalogo n D) L) :
    Y.x a 1 = (rpMasas Y a : ℂ) := by
  have h1 := rpUno Y.e.positiva
  have hr := realPorMargen (h.2.2 1 h1).1 Y.hcal (by simpa using hw 1 ⟨zero_le_one,le_rfl⟩) (fasePequena h h1)
  rw [rpMasas,if_pos ha]
  exact (Complex.conj_eq_iff_re.mp (hr a ha)).symm

/-- En un átomo con masa la suma de los campos es real. -/
theorem rpFase (h : Listo Y A) (hw : rpRecta w) (hq : ∀ a ∈ fibrasFila (catalogo n D) L, w a 1 = (q a : ℂ))
    (a : Finset ℕ) (ha : a ∈ fibrasFila (catalogo n D) L) :
    rpMasas Y a = q a * Real.exp (∑ i ∈ a, (Y.v i 1).re) ∧
      (q a = 0 ∨ ∑ i ∈ a, (Y.v i 1).im = 0) := by
  have h1 := rpUno Y.e.positiva
  have hy : Y.x a 1 = (q a : ℂ)*Complex.exp (∑ i ∈ a, Y.v i 1) := by rw [Y.hcal a ha 1,hq a ha]
  have hm := rpMasasReales h hw a ha
  by_cases h0 : q a = 0
  · refine ⟨?_,Or.inl h0⟩
    rw [hy,h0,Complex.ofReal_zero,zero_mul] at hm
    rw [h0,zero_mul]
    exact_mod_cast hm.symm
  · have hc : conj ((q a:ℂ)*Complex.exp (∑ i ∈ a, Y.v i 1)) = (q a:ℂ)*Complex.exp (∑ i ∈ a, Y.v i 1) := by
      rw [← hy,hm,Complex.conj_ofReal]
    have hf := faseNula h0 (fasePequena h h1 a ha) hc
    constructor
    · rw [hy,← hf,← Complex.ofReal_exp,← Complex.ofReal_mul] at hm
      rw [← Complex.re_sum]
      exact (Complex.ofReal_injective hm).symm
    · right
      rw [← Complex.im_sum,← hf,Complex.ofReal_im]

/-- Las masas finales son las equilibradas de la máscara, con los mismos pesos. -/
theorem rpEquilibradas (h : Listo Y A) (hw : rpRecta w)
    (hq : ∀ a ∈ fibrasFila (catalogo n D) L, w a 1 = (q a : ℂ))
    (hu : ∀ a ∈ fibrasFila (catalogo n D) L, q a = ω a * Real.exp (∑ i ∈ a, u i)) :
    (∀ a ∈ fibrasFila (catalogo n D) L, rpMasas Y a = ω a * Real.exp (∑ i ∈ a, (u i + (Y.v i 1).re))) ∧
      Masas (catalogo n D) ω L (rpMasas Y) := by
  have hd : ∀ a ∈ fibrasFila (catalogo n D) L,
      rpMasas Y a = ω a * Real.exp (∑ i ∈ a, (u i + (Y.v i 1).re)) := by
    intro a ha
    rw [(rpFase h hw hq a ha).1,hu a ha,sum_add_distrib,Real.exp_add,mul_assoc]
  refine ⟨hd,fun a ha => if_neg ha,⟨_,hd⟩,fun i hi => ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← (h.2.2 1 (rpUno Y.e.positiva)).1 i hi]
  exact sum_congr rfl fun a ha => (rpMasasReales h hw a (mem_filter.mp ha).1).symm

/-- Valor en uno: el potencial de la máscara más los potenciales de línea del punto de partida. -/
theorem rpFinal (h : Listo Y A) (hw : rpRecta w) (hR : R = ejesF n L) (hC : C = ejesC n L)
    (hω : ∀ a, 0 ≤ ω a) (hq : ∀ a ∈ fibrasFila (catalogo n D) L, w a 1 = (q a : ℂ))
    (hu : ∀ a ∈ fibrasFila (catalogo n D) L, q a = ω a * Real.exp (∑ i ∈ a, u i)) :
    punto Y = ((potPesos J n (catalogo n D) ω L + ∑ i ∈ L, u i : ℝ) : ℂ) := by
  obtain ⟨hd,hm⟩ := rpEquilibradas h hw hq hu
  have him : ∑ i ∈ L, (Y.v i 1).im = 0 := by
    rw [← porLineas hm]
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨h1,h2⟩ := rpFase h hw hq a ha
    rcases h2 with h2 | h2
    · rw [h1,h2,zero_mul,zero_mul]
    · rw [h2,mul_zero]
  have hs : ReinasCorrespondencia.sumaCampo L Y.v 1 = ((∑ i ∈ L, (Y.v i 1).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ReinasCorrespondencia.sumaCampo,Complex.re_sum,Complex.ofReal_re]
    · rw [ReinasCorrespondencia.sumaCampo,Complex.im_sum,Complex.ofReal_im,him]
  rw [puntoEsBalance Y hR hC (rpMasasReales h hw),hs,potDeMasas hω hm hd,← Complex.ofReal_sub,sum_add_distrib]
  congr 1
  ring

/-- Coste común de todas las opciones de la fila. -/
def rpCoste (A K B : ℝ) (J : ℕ) : ℝ :=
  1 + 2*((4+2*costeCalibre K A B)*5) + costeCalibre K A B + 2*rpResto A K B J

/-- Comparación de una hija con el padre. Las dos cotas del resto vienen de `rpRama`. -/
theorem rpVariacion {d : Finset ℕ} {R' C' : Finset ℕ} {Z : DatosRama n s J p b B K r D L R C w}
    {X : DatosRama n (s-1) J p b B K r D (L \ d) R' C' w} (hv : Z.v = fun _ _ => 0) (hx : Z.x = w)
    (hB : 1 ≤ B) (hA : 2 ≤ A) (hs : 1 < s) (hc : d.card ≤ 4) (hX : Listo X A)
    (hL : ∀ z ∈ tubo r, ∀ i ∈ L, ∑ a ∈ ramaFila (catalogo n D) L i, ‖w a z‖ ≤ 5)
    (hf : ∀ z ∈ tubo r, ∀ i, ‖X.v i z‖ ≤ 80*(2*(2*A))*B/s) {f g : ℂ → ℂ}
    (h1 : ∀ z ∈ tubo r, |(f z - (logPlano s + (localAccion Z z - localAccion Z 0) -
        ReinasCorrespondencia.sumaCampo L Z.v z)).re| ≤ rpResto A K B J)
    (h2 : ∀ z ∈ tubo r, |(g z - (logPlano (s-1) + (localAccion X z - localAccion X 0) -
        ReinasCorrespondencia.sumaCampo (L \ d) X.v z)).re| ≤ rpResto A K B J) :
    ∀ z ∈ tubo r, (g z - f z).re ≤ rpCoste A K B J := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hb := zero_le_one.trans hB
  have hp : 0 ≤ 80*(2*(2*A))*B/s := by positivity
  have hsum (z) (hz : z ∈ tubo r) : ∑ i ∈ L, ‖X.v i z‖ ≤ costeCalibre K A B := by
    refine (sum_le_sum fun i _ => hf z hz i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right Z.ht hp).trans_eq
      (by unfold costeCalibre; rw [mul_assoc,mul_div_cancel₀ _ hs'.ne'])
  have hacc (z) (hz : z ∈ tubo r) : ‖localAccion X z - localAccion Z z‖ ≤ (4+2*costeCalibre K A B)*5 := by
    unfold localAccion
    rw [hx]
    exact cambioAccion X.hcal (fasePequena hX hz) (hL z hz) hc (hsum z hz)
  intro z hz
  have h0 := rpCero (r:=r) Z.e.positiva
  have e1 := (abs_le.mp (h1 z hz)).1
  have e2 := (abs_le.mp (h2 z hz)).2
  have e3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hacc z hz))).2
  have e4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hacc 0 h0))).1
  have e5 := planoBaja hs
  have e6 : ‖ReinasCorrespondencia.sumaCampo (L \ d) X.v z‖ ≤ costeCalibre K A B :=
    (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => norm_nonneg _).trans
      (hsum z hz))
  have e7 := (abs_le.mp ((Complex.abs_re_le_norm _).trans e6)).1
  have e8 : ReinasCorrespondencia.sumaCampo L Z.v z = 0 := by simp [ReinasCorrespondencia.sumaCampo,hv]
  rw [e8] at e1
  simp only [Complex.add_re,Complex.sub_re,Complex.zero_re] at e1 e2 e3 e4 e5 ⊢
  unfold rpCoste
  linarith only [e1,e2,e3,e4,e5,e7]

/-- Una máscara con fondo axial sólo tiene líneas del tablero. -/
theorem rpSeis (H : FondoAxial (catalogo n D) L (ejesF n L) (ejesC n L) s) : L.card ≤ 6*n := by
  rw [← card_range (6*n)]
  refine card_le_card fun v hv => mem_range.mpr ?_
  by_cases h1 : v ∈ ejesF n L
  · have := (enFilas.mp h1).2
    omega
  by_cases h2 : v ∈ ejesC n L
  · have := (enColumnas.mp h2).2
    omega
  rcases enCatalogo.mp (H.vac v hv h1 h2) with h | ⟨i,hi,k,_,h⟩
  · rcases (ReinasTrayecto.memAtomo.mp h).2 with ⟨i,k,h⟩ | ⟨k,_,hk,h⟩
    · have := congrArg card h
      rw [ReinasMascara.cardCuatro,card_singleton] at this
      omega
    · rw [singleton_inj.mp h]
      exact hk
  · have h3 : i ∈ ({v} : Finset ℕ) := h ▸ mem_insert_self _ _
    have := (enFilas.mp hi).2
    rw [mem_singleton.mp h3] at this
    omega

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.rpFinal
#print axioms ReinasLlegadaSeis.rpVariacion
#print axioms ReinasLlegadaSeis.rpSeis
