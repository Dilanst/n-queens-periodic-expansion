import ReinasExtraccion

/-! Del inventario de puertos a los grados auxiliares del artículo 6.
Una arista del campo orientada por el primer puerto guarda l sitios
cuadráticos y l+1 tramos. La arista de longitud cero es necesariamente
el campo elemental. Una identidad del diagrama comprimido no se abre.
-/
namespace ReinasCorrespondencia
noncomputable section
open Finset ReinasCoste ReinasExtraccion ReinasRecorte
open scoped Classical
set_option maxHeartbeats 1400000

/-- Cada entero de la lista representa un grado positivo menos uno.
La selección de campo se lee sólo en tramos 0,…,l. -/
structure Cadena where
  sitios : List ℕ
  usaCampo : ℕ → Bool

def longitud (c : Cadena) : ℕ := c.sitios.length

def tramos (c : Cadena) : Finset ℕ :=
  (range (longitud c + 1)).filter fun i => longitud c = 0 ∨ c.usaCampo i = true

theorem numeroTramos (c : Cadena) :
    (tramos c).card ≤ 1 + longitud c ∧ 1 ≤ (tramos c).card + longitud c := by
  have h : (tramos c).card ≤ longitud c + 1 := by
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le
  by_cases hl : longitud c = 0
  · simp [tramos, hl]
  · omega

/-- Se indexa cada pareja por su extremo de menor orden, como en D.k. -/
def enlaces (D : Diagrama) : Finset Puerto :=
  D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden

structure Ficha (D : Diagrama) where
  orden : Fin D.q → ℕ
  cadena : Puerto → Cadena

section
variable {D : Diagrama} (A : Ficha D)

def longitudTotal : ℕ := ∑ p ∈ enlaces D, longitud (A.cadena p)
def paresElementales : ℕ := ∑ p ∈ enlaces D, (tramos (A.cadena p)).card
def gradoSitios : ℕ := (∑ i, (A.orden i + 1)) +
    ∑ p ∈ enlaces D, (longitud (A.cadena p) + (A.cadena p).sitios.sum)

theorem puenteGrados :
    D.q + longitudTotal A ≤ gradoSitios A ∧
    paresElementales A ≤ D.k + longitudTotal A ∧ D.k ≤ paresElementales A + longitudTotal A := by
  have e : (enlaces D).card = D.k := rfl
  have t : (∑ _ ∈ enlaces D, (1:ℕ)) = D.k := by simp [e]
  refine ⟨?_, ?_, ?_⟩
  · unfold gradoSitios longitudTotal
    simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, mul_one]
    omega
  · unfold paresElementales longitudTotal
    rw [← t, ← sum_add_distrib]
    exact sum_le_sum fun p _ => (numeroTramos _).1
  · unfold paresElementales longitudTotal
    rw [← t, ← sum_add_distrib]
    exact sum_le_sum fun p _ => (numeroTramos _).2

/-- Sólo el tramo adyacente determina si el puerto original es de campo.
Los dos extremos pueden tener estados distintos. -/
def enCampo (p : Puerto) : Prop :=
  D.tipo p = .campo ∧
    (if p.orden < (D.par p).orden then 0 ∈ tramos (A.cadena p)
     else longitud (A.cadena (D.par p)) ∈ tramos (A.cadena (D.par p)))

def extremos : Finset Puerto := D.Puertos.filter (enCampo A)
def ocupados : Finset Puerto :=
  (enlaces D).filter fun p => (tramos (A.cadena p)).Nonempty

theorem ocupadosLe : (ocupados A).card ≤ paresElementales A := by
  calc
    _ = ∑ _ ∈ ocupados A, (1:ℕ) := by simp
    _ ≤ ∑ p ∈ ocupados A, (tramos (A.cadena p)).card :=
      sum_le_sum fun p h => card_pos.mpr (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem extremosLe (hv : D.Valido) : (extremos A).card ≤ 2*paresElementales A := by
  have hsub : extremos A ⊆ ocupados A ∪ (ocupados A).image D.par := by
    intro p hp
    obtain ⟨hp, ht, he⟩ := mem_filter.mp hp
    obtain ⟨hp', hpp, hne, htt⟩ := v_par hv hp
    by_cases h : p.orden < (D.par p).orden
    · rw [if_pos h] at he
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,ht,h⟩,⟨0,he⟩⟩)
    · rw [if_neg h] at he
      have ho : (D.par p).orden < (D.par (D.par p)).orden := by
        rw [hpp]
        have := show p.orden ≠ (D.par p).orden from fun e => hne (orden_inj e).symm
        omega
      exact mem_union_right _ (mem_image.mpr ⟨D.par p,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hp', htt.trans ht, ho⟩, ⟨_,he⟩⟩, hpp⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have hi := card_image_le (s := ocupados A) (f := D.par)
  have ht := ocupadosLe A
  omega

/-- Un nudo libre no tiene identidad a sitio ordinario ni cuadrático.
El único extremo que puede quedar sin cobrar es la identidad a la marca. -/
def libres : Finset ℕ :=
  (range D.m).filter fun k => ∀ t < D.puertos k,
    enCampo A (.nudo k t) ∨
    (D.tipo (.nudo k t) = .identidad ∧ D.par (.nudo k t) = .marca)

def marcaCampo : Finset Puerto :=
  if Puerto.marca ∈ extremos A then {Puerto.marca} else ∅

def marcaIdentidad : Finset Puerto :=
  if Puerto.marca ∈ D.Puertos ∧ Puerto.marca ∉ extremos A then {D.par .marca} else ∅

theorem conservaMarca :
    (marcaIdentidad A).card + (marcaCampo A).card = D.xb + D.xd := by
  by_cases he : Puerto.marca ∈ extremos A
  · have hm := (marca_mem D).mp (mem_filter.mp he).1
    cases ht : D.tipo .marca <;>
      simp [marcaIdentidad, marcaCampo, he, Diagrama.xb, Diagrama.xd, hm, ht]
  · cases ht : D.tipo .marca <;> cases hm : D.marca.isSome <;>
      simp [marcaIdentidad, marcaCampo, he, Diagrama.xb, Diagrama.xd, ht, marca_mem, hm]

def tresPuertos : Finset Puerto :=
  (libres A ×ˢ range 3).image (fun x => Puerto.nudo x.1 x.2)

theorem tresPorLibre : (tresPuertos A).card = 3 * (libres A).card := by
  have hi : Function.Injective (fun x : ℕ × ℕ => Puerto.nudo x.1 x.2) :=
    fun _ _ h => Prod.ext (Puerto.nudo.inj h).1 (Puerto.nudo.inj h).2
  rw [tresPuertos, card_image_of_injective _ hi, card_product, card_range, Nat.mul_comm]

theorem pagoLibres (hv : D.Valido) :
    3*(libres A).card + (marcaCampo A).card ≤
      2*paresElementales A + (marcaIdentidad A).card := by
  have h1 : tresPuertos A ⊆ extremos A ∪ marcaIdentidad A := by
    intro p hp
    obtain ⟨⟨k,t⟩, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨hk, ht⟩ := mem_product.mp ht
    obtain ⟨hk, h⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk
    have ht' := lt_of_lt_of_le (mem_range.mp ht) (v_puertos hv hk')
    have hmem := (nudo_mem D k t).mpr ⟨hk',ht'⟩
    rcases h t ht' with h | ⟨he, hm⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hmem,h⟩)
    · obtain ⟨hm',hpar,_,htipo⟩ := v_par hv hmem
      rw [hm] at hm' hpar htipo
      have hno : Puerto.marca ∉ extremos A := fun h' =>
        by have hc := (mem_filter.mp h').2.1; rw [htipo, he] at hc; contradiction
      exact mem_union_right _ (by rw [marcaIdentidad, if_pos ⟨hm',hno⟩, hpar]; simp)
  have h2 : marcaCampo A ⊆ extremos A := by
    unfold marcaCampo
    split
    · exact singleton_subset_iff.mpr (by assumption)
    · exact empty_subset _
  have dis : Disjoint (tresPuertos A) (marcaCampo A) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨⟨k,t⟩, _, rfl⟩ := mem_image.mp hp
    unfold marcaCampo at h
    split at h <;> simp at h
  have h3 : tresPuertos A ∪ marcaCampo A ⊆ extremos A ∪ marcaIdentidad A :=
    union_subset h1 (h2.trans (subset_union_left))
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis, tresPorLibre] at h4
  have := extremosLe A hv
  omega

def gradoAuxiliar : ℕ := paresElementales A + (marcaIdentidad A).card - (libres A).card

theorem gradoSinTruncar (hv : D.Valido) :
    gradoAuxiliar A + (libres A).card = paresElementales A + (marcaIdentidad A).card ∧
    (libres A).card + ((marcaIdentidad A).card + (marcaCampo A).card) ≤ 2*gradoAuxiliar A ∧
    paresElementales A + ((marcaIdentidad A).card + (marcaCampo A).card) ≤ 3*gradoAuxiliar A := by
  have := pagoLibres A hv
  unfold gradoAuxiliar
  omega

theorem gradoCero (hv : D.Valido) (hc : D.Conexo) (hz : D.coste = 0) :
    gradoAuxiliar A = 0 := by
  obtain ⟨F,_,he⟩ := (costeCeroFinal D hv hc).2.1 hz
  have hk : D.k = 0 := by rw [he, doble_k]
  have hm : D.xb + D.xd = 0 := by rw [he, (doble_xb F).1, (doble_xb F).2]
  have hs : enlaces D = ∅ := card_eq_zero.mp hk
  have h0 : paresElementales A = 0 := by simp [paresElementales, hs]
  have := conservaMarca A
  unfold gradoAuxiliar
  omega

theorem rastroFicha (hv : D.Valido) (hc : D.Conexo) :
    Rastro D (gradoSitios A) (gradoAuxiliar A) := by
  by_cases hz : D.coste = 0
  · exact Or.inl ⟨hz,gradoCero A hv hc hz⟩
  have h0 := (costeCeroFinal D hv hc).1
  have ⟨h1,h2,h3⟩ := puenteGrados A
  exact Or.inr ⟨by omega, paresElementales A, longitudTotal A, (libres A).card,
    (marcaIdentidad A).card, (marcaCampo A).card, conservaMarca A,
    h1,h2,h3,(gradoSinTruncar A hv).1,pagoLibres A hv⟩

end

abbrev Fichas {T : Tablero} (X : Campos T) :=
  ∀ D : Diagrama, (redAbierta X D).indice → Ficha D

def grados {T : Tablero} {X : Campos T} (L : Fichas X) : GradosRed X :=
  fun D i => (gradoSitios (L D i), gradoAuxiliar (L D i))

theorem registradas {T : Tablero} (X : Campos T) (L : Fichas X) :
    Registradas X (grados L) :=
  fun D hv hc i _ _ => rastroFicha (L D i) hv hc

end
end ReinasCorrespondencia
