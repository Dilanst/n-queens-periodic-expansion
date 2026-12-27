import ReinasC2Pesos

/-! Artículo 6, ins_grado. Se lee la identidad del extremo ANTES de
contraer las aristas. Una misma línea pegada en varios puertos sólo
pierde una suma libre. La marca se cuenta aparte. -/
namespace ReinasC2Absorcion.Grado
open Finset ReinasCoste ReinasRecorte ReinasCorrespondencia ReinasUnica
open ReinasExtraccion hiding lee leeSuma
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2600

section
variable {D : Diagrama} (A : Ficha D)

/-- Vista desde el puerto p, la cadena empieza en su primer tramo.
En el extremo final se invierte el orden de los tramos. -/
def vista (p : Puerto) : Cadena :=
  if p.orden < (D.par p).orden then A.cadena p
  else invierte (A.cadena (D.par p))

/-- Una identidad hacia un sitio absorbido exige una cadena no vacía.
Un enlace de longitud cero siempre aporta el campo elemental. -/
def pegado (p : Puerto) : Prop :=
  D.tipo p = .campo ∧ 0 < longitud (vista A p) ∧ (vista A p).usaCampo 0 = false

theorem vistaCampo (p : Puerto) :
    enCampo A p ↔ D.tipo p = .campo ∧ 0 ∈ tramos (vista A p) := by
  unfold enCampo vista
  by_cases h : p.orden < (D.par p).orden
  · simp only [if_pos h]
  · simp only [if_neg h, (invierteExtremos _).2.1]

theorem extremo (p : Puerto) :
    pegado A p ↔ D.tipo p = .campo ∧ ¬ enCampo A p := by
  rw [vistaCampo]
  by_cases h : D.tipo p = .campo
  · by_cases hl : longitud (vista A p) = 0
    · simp [pegado, h, tramos, hl]
    · simp [pegado, h, tramos, hl, Nat.pos_iff_ne_zero]
  · simp [pegado, h]

/-- Corrección de la cuenta comprimida. Se filtran nudos, no puertos. -/
def sujetos : Finset ℕ :=
  (cb_libres D).filter fun k => ∃ t < D.puertos k, pegado A (.nudo k t)

theorem libreComprimido (hv : D.Valido) : libres A ⊆ cb_libres D := by
  intro k hk
  obtain ⟨hk,h⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, ?_⟩
  rintro ⟨i,F,t,hi,hF,ht,hp⟩
  obtain ⟨hp',hpp,_,htt⟩ := v_par hv ((sitio_mem D i F).mpr ⟨hi,hF⟩)
  rw [hp] at hp' hpp htt
  rcases h t ((nudo_mem D k t).mp hp').2 with hf | hm
  · have he := hf.1
    rw [htt,ht] at he
    contradiction
  · rw [hm.2] at hpp
    contradiction

theorem libresExactos (hv : D.Valido) :
    libres A = cb_libres D \ sujetos A := by
  ext k
  rw [mem_sdiff]
  constructor
  · intro hk
    refine ⟨libreComprimido A hv hk, ?_⟩
    intro h
    obtain ⟨_, t, ht, hp⟩ := mem_filter.mp h
    obtain ⟨hc,hn⟩ := (extremo A _).mp hp
    rcases (mem_filter.mp hk).2 t ht with he | he
    · exact hn he
    · rw [he.1] at hc
      contradiction
  · rintro ⟨hk,h⟩
    refine mem_filter.mpr ⟨(mem_filter.mp hk).1, ?_⟩
    intro t ht
    by_cases hc : D.tipo (.nudo k t) = .campo
    · left
      by_contra he
      exact h (mem_filter.mpr ⟨hk,t,ht,(extremo A _).mpr ⟨hc,he⟩⟩)
    · have hp : Puerto.nudo k t ∈ cb_P D k :=
        mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
      have hz := (mem_filter.mp (cb_P_sub hv hk hp)).2.2
      right
      refine ⟨?_, hz.resolve_left hc⟩
      cases he : D.tipo (.nudo k t) with
      | identidad => rfl
      | campo => exact (hc he).elim

theorem cuenta (hv : D.Valido) :
    (libres A).card + (sujetos A).card = D.f := by
  have hs : sujetos A ⊆ cb_libres D := filter_subset _ _
  rw [libresExactos A hv, cb_f]
  exact Finset.card_sdiff_add_card_eq_card hs

theorem marcaEnExtremo :
    (marcaIdentidad A).card = D.xb +
      (if Puerto.marca ∈ D.Puertos ∧ pegado A .marca then 1 else 0) := by
  by_cases he : enCampo A .marca
  · cases hm : D.marca.isSome <;>
      simp [extremo, marcaIdentidad, extremos, marca_mem, hm, he.1, he, Diagrama.xb]
  · cases ht : D.tipo .marca <;> cases hm : D.marca.isSome <;>
      simp [extremo, marcaIdentidad, extremos, marca_mem, hm, ht, he, Diagrama.xb]

/-- Corrección explícita del grado si se parte de f en el diagrama
comprimido. Ni el signo ni el número de correcciones dependen del
número de puertos por los que quede sujeta una misma línea. -/
theorem gradoConSujetos (hv : D.Valido) :
    gradoAuxiliar A + D.f = paresElementales A + D.xb +
      (if Puerto.marca ∈ D.Puertos ∧ pegado A .marca then 1 else 0) +
      (sujetos A).card := by
  rw [← cuenta A hv, ← Nat.add_assoc, (gradoSinTruncar A hv).1, marcaEnExtremo,
    ← Nat.add_assoc]

end

/-- Factor de cada apertura física evaluada sobre los ejes originales.
Para la sustitución del artículo z = s/M, para el coeficiente z = s. -/
def multiplicador (z : ℂ) {D : Diagrama} (A : Ficha D) : ℂ :=
  ((∏ p ∈ enlaces D, ∏ _ ∈ tramos (A.cadena p), z) *
   (∏ _ ∈ marcaIdentidad A, z)) / (∏ _ ∈ libres A, z)

theorem escala {D : Diagrama} (A : Ficha D) (hv : D.Valido) (z : ℂ) (hz : z ≠ 0) :
    multiplicador z A = z^(gradoAuxiliar A) := by
  simp only [multiplicador, prod_const, prod_pow_eq_pow_sum]
  rw [div_eq_iff (pow_ne_zero _ hz), ← pow_add, ← pow_add, (gradoSinTruncar A hv).1,
    paresElementales]

variable {s : ℕ} {K : ℝ} (M : Motor s K) (D : Diagrama)

/-- Los productos conservan sus signos y todas las etiquetas originales.
El multiplicador está dentro de la suma, antes de extraer el grado. -/
def abierta (z : ℂ) (a g : ℕ) : ℂ :=
  ∑ t ∈ (redAbierta M.X D).claves with ordenes M D t = (a,g),
    multiplicador z (fichasRed M.etiquetas D t) * (redAbierta M.X D).peso t

theorem conservacion (hv : D.Valido) (z : ℂ) (hz : z ≠ 0) (a g : ℕ) :
    abierta M D z a g = z^g * ReinasC2Pesos.Ventanas.peso M D a g := by
  rw [abierta, ReinasC2Pesos.Ventanas.peso, porGrados, mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  have hg := congrArg Prod.snd (mem_filter.mp ht).2
  change gradoAuxiliar (fichasRed M.etiquetas D t) = g at hg
  rw [escala _ hv z hz,hg]

include M in
theorem escalaNoNula : (s : ℂ) ≠ 0 := by
  have hs : 1 ≤ (s : ℝ) := by rw [← M.escala]; exact M.tam.1
  have h : 1 ≤ s := by exact_mod_cast hs
  exact_mod_cast (Nat.ne_of_gt (show 0 < s from h))

theorem fisica (hv : D.Valido) (a g : ℕ) :
    abierta M D (s : ℂ) a g = (s : ℂ)^g * ReinasC2Pesos.Ventanas.peso M D a g :=
  conservacion M D hv s (escalaNoNula M) a g

theorem sobreEjes (hv : D.Valido) (N : ℕ) (hN : 0 < N) (a g : ℕ) :
    abierta M D ((s : ℂ)/N) a g = ((s : ℂ)/N)^g * ReinasC2Pesos.Ventanas.peso M D a g :=
  conservacion M D hv _ (div_ne_zero (escalaNoNula M) (by exact_mod_cast hN.ne')) a g

end
end ReinasC2Absorcion.Grado
