import ReinasCoste.GrafosMeta
import ReinasCoste.Coste

/-!
# Finitud de los diagramas de cada coste

Con las dos cotas de grafos, los diagramas válidos y conexos de coste j son finitos: no los hay de coste
negativo; los de coste cero son los dobles cerrados; en coste positivo, eq:size acota q y k, y con ellos el
número de nudos y el de puertos de cada nudo. Un diagrama válido con esas cotas está determinado por un
número finito de datos. De ahí que U_j y V_j sean sumas finitas.
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Puertos de nudo -/

/-- Los puertos de tipo campo son a lo sumo 2k. -/
theorem fn_campo {D : Diagrama} (hv : D.Valido) :
    (D.Puertos.filter fun p => D.tipo p = .campo).card ≤ 2 * D.k := by
  set A := D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden
  have hk : D.k = A.card := rfl
  have hsub : (D.Puertos.filter fun p => D.tipo p = .campo) ⊆ A ∪ A.image D.par := by
    intro p hp
    obtain ⟨hpP, hc⟩ := mem_filter.mp hp
    obtain ⟨hp', hpp, hne, ht⟩ := v_par hv hpP
    have hord : p.orden ≠ (D.par p).orden := fun h => hne (orden_inj h).symm
    rcases Nat.lt_or_gt_of_ne hord with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hpP, hc, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨D.par p, mem_filter.mpr ⟨hp', by rw [ht, hc], ?_⟩, hpp⟩)
      rw [hpp]
      exact h
  have h1 := card_le_card hsub
  have h2 := card_union_le A (A.image D.par)
  have h3 := card_image_le (s := A) (f := D.par)
  omega

/-- Los puertos de sitio y el de la marca son a lo sumo 4q + 1. -/
theorem fn_noNudo (D : Diagrama) :
    (D.Puertos.filter fun p => p.esNudo = false).card ≤ 4 * D.q + 1 := by
  have hsub : (D.Puertos.filter fun p => p.esNudo = false) ⊆
      ((range D.q ×ˢ (univ : Finset Fam)).image fun x => Puerto.sitio x.1 x.2) ∪ {Puerto.marca} := by
    intro p hp
    obtain ⟨hpP, hn⟩ := mem_filter.mp hp
    cases p with
    | sitio i F =>
      rw [sitio_mem] at hpP
      exact mem_union_left _ (mem_image.mpr ⟨(i, F), by simp [hpP.1], rfl⟩)
    | nudo κ t => simp [Puerto.esNudo] at hn
    | marca => exact mem_union_right _ (mem_singleton_self _)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((range D.q ×ˢ (univ : Finset Fam)).image fun x => Puerto.sitio x.1 x.2)
    {Puerto.marca}
  have h3 := card_image_le (s := range D.q ×ˢ (univ : Finset Fam))
    (f := fun x : ℕ × Fam => Puerto.sitio x.1 x.2)
  have h4 : (range D.q ×ˢ (univ : Finset Fam)).card = D.q * 4 := by
    rw [card_product, card_range, card_univ]
    rfl
  rw [card_singleton] at h2
  omega

/-- Los puertos de nudo son a lo sumo 4q + 1 + 2k: los que no van al campo van a sitios o a la marca. -/
theorem fn_nudoP {D : Diagrama} (hv : D.Valido) :
    (D.Puertos.filter fun p => p.esNudo = true).card ≤ 4 * D.q + 1 + 2 * D.k := by
  have hsub : (D.Puertos.filter fun p => p.esNudo = true) ⊆
      (D.Puertos.filter fun p => p.esNudo = false).image D.par ∪
        D.Puertos.filter fun p => D.tipo p = .campo := by
    intro p hp
    obtain ⟨hpP, hn⟩ := mem_filter.mp hp
    cases ht : D.tipo p with
    | campo => exact mem_union_right _ (mem_filter.mpr ⟨hpP, ht⟩)
    | identidad =>
      obtain ⟨hp', hpp, -, -⟩ := v_par hv hpP
      have hnn := (v_ident hv hpP ht).2
      have hf : (D.par p).esNudo = false := by
        cases h : (D.par p).esNudo
        · rfl
        · exact absurd ⟨hn, h⟩ hnn
      exact mem_union_left _ (mem_image.mpr ⟨D.par p, mem_filter.mpr ⟨hp', hf⟩, hpp⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le ((D.Puertos.filter fun p => p.esNudo = false).image D.par)
    (D.Puertos.filter fun p => D.tipo p = .campo)
  have h3 := card_image_le (s := D.Puertos.filter fun p => p.esNudo = false) (f := D.par)
  have h4 := fn_noNudo D
  have h5 := fn_campo hv
  omega

/-- El número de nudos es a lo sumo 4q + 1 + 2k. -/
theorem fn_m_le {D : Diagrama} (hv : D.Valido) : D.m ≤ 4 * D.q + 1 + 2 * D.k := by
  have hsub : (range D.m).image (fun κ => Puerto.nudo κ 0) ⊆
      D.Puertos.filter fun p => p.esNudo = true := by
    intro p hp
    obtain ⟨κ, hκ, rfl⟩ := mem_image.mp hp
    rw [mem_range] at hκ
    refine mem_filter.mpr ⟨(nudo_mem D κ 0).mpr ⟨hκ, ?_⟩, rfl⟩
    have := v_puertos hv hκ
    omega
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h => (Puerto.nudo.inj h).1), card_range] at h1
  have := fn_nudoP hv
  omega

/-- Cada nudo tiene a lo sumo 4q + 1 + 2k puertos. -/
theorem fn_puertos_le {D : Diagrama} (hv : D.Valido) (κ : ℕ) : D.puertos κ ≤ 4 * D.q + 1 + 2 * D.k := by
  by_cases hκ : κ < D.m
  · have hsub : (range (D.puertos κ)).image (Puerto.nudo κ) ⊆
        D.Puertos.filter fun p => p.esNudo = true := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
      rw [mem_range] at ht
      exact mem_filter.mpr ⟨(nudo_mem D κ t).mpr ⟨hκ, ht⟩, rfl⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => (Puerto.nudo.inj h).2), card_range] at h1
    have := fn_nudoP hv
    omega
  · rw [(v_norm hv (by omega)).1]
    omega

/-! ## Diagramas acotados -/

/-- Los puertos de índices menores que `b`. -/
def fn_Ub (b : ℕ) : Finset Puerto :=
  ((range b ×ˢ (univ : Finset Fam)).image fun x => Puerto.sitio x.1 x.2) ∪
    ((range b ×ˢ range b).image fun x => Puerto.nudo x.1 x.2) ∪ {Puerto.marca}

/-- Pertenencia de los puertos de sitio. -/
theorem fn_sitio_Ub (b i : ℕ) (F : Fam) : Puerto.sitio i F ∈ fn_Ub b ↔ i < b := by
  simp [fn_Ub]

/-- Pertenencia de los puertos de nudo. -/
theorem fn_nudo_Ub (b κ t : ℕ) : Puerto.nudo κ t ∈ fn_Ub b ↔ κ < b ∧ t < b := by
  simp [fn_Ub]

/-- El puerto de la marca está siempre. -/
theorem fn_marca_Ub (b : ℕ) : Puerto.marca ∈ fn_Ub b := by
  simp [fn_Ub]

/-- Los puertos de un diagrama acotado por `b` están en `fn_Ub b`. -/
theorem fn_puertos_Ub {D : Diagrama} {b : ℕ} (hq : D.q ≤ b) (hm : D.m ≤ b)
    (hp : ∀ κ, D.puertos κ ≤ b) : ∀ p ∈ D.Puertos, p ∈ fn_Ub b := by
  intro p h
  cases p with
  | sitio i F =>
    rw [sitio_mem] at h
    rw [fn_sitio_Ub]
    omega
  | nudo κ t =>
    rw [nudo_mem] at h
    rw [fn_nudo_Ub]
    have := hp κ
    omega
  | marca => exact fn_marca_Ub b

/-- Los datos de un diagrama acotado por `b`. -/
abbrev fn_Cod (b : ℕ) : Type :=
  Fin (b + 1) × Fin (b + 1) × (Fin b → Finset Fam) × (Fin b → Fam) × (Fin b → Fin (b + 1)) ×
    Option Fam × (fn_Ub b → fn_Ub b) × (fn_Ub b → Bool)

/-- El diagrama de unos datos. -/
def fn_dec (b : ℕ) (c : fn_Cod b) : Diagrama where
  q := c.1
  dirs := fun i => if h : i < b then c.2.2.1 ⟨i, h⟩ else ∅
  m := c.2.1
  fam := fun κ => if h : κ < b then c.2.2.2.1 ⟨κ, h⟩ else .R
  puertos := fun κ => if h : κ < b then c.2.2.2.2.1 ⟨κ, h⟩ else 0
  marca := c.2.2.2.2.2.1
  par := fun p => if h : p ∈ fn_Ub b then (c.2.2.2.2.2.2.1 ⟨p, h⟩).1 else p
  tipo := fun p => if h : p ∈ fn_Ub b then
    (if c.2.2.2.2.2.2.2 ⟨p, h⟩ then .campo else .identidad) else .identidad

/-- Hay un número finito de diagramas válidos con q, m y los puertos de cada nudo acotados por `b`. -/
theorem fn_acotados (b : ℕ) :
    {D : Diagrama | D.Valido ∧ D.q ≤ b ∧ D.m ≤ b ∧ ∀ κ, D.puertos κ ≤ b}.Finite := by
  refine (Set.finite_range (fn_dec b)).subset ?_
  rintro D ⟨hv, hq, hm, hp⟩
  have hU := fn_puertos_Ub hq hm hp
  have hpar : ∀ p : fn_Ub b, D.par p.1 ∈ fn_Ub b := by
    rintro ⟨p, hpU⟩
    by_cases hpD : p ∈ D.Puertos
    · exact hU _ (v_par hv hpD).1
    · rw [(v_fuera hv hpD).1]
      exact hpU
  refine ⟨(⟨D.q, by omega⟩, ⟨D.m, by omega⟩, fun i => D.dirs i, fun κ => D.fam κ,
    fun κ => ⟨D.puertos κ, by have := hp κ; omega⟩, D.marca, fun p => ⟨D.par p.1, hpar p⟩,
    fun p => decide (D.tipo p.1 = .campo)), ?_⟩
  apply Diagrama.ext
  · rfl
  · funext i
    show (if h : i < b then D.dirs i else ∅) = D.dirs i
    split_ifs with h
    · rfl
    · exact (v_dirs hv (by omega)).symm
  · rfl
  · funext κ
    show (if h : κ < b then D.fam κ else .R) = D.fam κ
    split_ifs with h
    · rfl
    · exact (v_norm hv (by omega)).2.symm
  · funext κ
    show (if h : κ < b then D.puertos κ else 0) = D.puertos κ
    split_ifs with h
    · rfl
    · exact (v_norm hv (by omega)).1.symm
  · rfl
  · funext p
    show (if h : p ∈ fn_Ub b then D.par p else p) = D.par p
    split_ifs with h
    · rfl
    · exact ((v_fuera hv (fun h' => h (hU p h'))).1).symm
  · funext p
    show (if h : p ∈ fn_Ub b then
      (if decide (D.tipo p = .campo) then Tipo.campo else .identidad) else .identidad) = D.tipo p
    by_cases h : p ∈ fn_Ub b
    · rw [dif_pos h]
      cases ht : D.tipo p <;> simp
    · rw [dif_neg h]
      exact ((v_fuera hv (fun h' => h (hU p h'))).2).symm

/-! ## Finitud -/

/-- Con las dos cotas de grafos, hay un número finito de diagramas válidos y conexos de cada coste. -/
theorem finitudCond : CotaRango → CobroExtremos → LeyFinitud := by
  intro hR hE j
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · refine Set.finite_empty.subset ?_
    rintro D ⟨hv, hc, rfl⟩
    have := (costeCero hR hE D hv hc).1
    omega
  · refine (Set.finite_range dobleCerrado).subset ?_
    rintro D ⟨hv, hc, h0⟩
    obtain ⟨S, -, rfl⟩ := (costeCero hR hE D hv hc).2.1 h0
    exact ⟨S, rfl⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
    refine (fn_acotados (26 * n + 1)).subset ?_
    rintro D ⟨hv, hc, hcost⟩
    obtain ⟨t1, t2⟩ := tamano hR hE D hv hc (by omega)
    have hm := fn_m_le hv
    have hp := fn_puertos_le hv
    refine ⟨hv, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro κ
      have := hp κ
      omega

/-- Con las dos cotas de grafos, U_j y V_j son sumas finitas sobre los diagramas de coste j. -/
theorem sumasFinitasCond : CotaRango → CobroExtremos → LeySumasFinitas := by
  intro hR hE j T
  have hfin := finitudCond hR hE j
  constructor
  · have hA : {D : Diagrama | D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = j}.Finite :=
      hfin.subset fun D hD => ⟨hD.1, hD.2.1, hD.2.2.2⟩
    refine ⟨hA.toFinset, fun D => hA.mem_toFinset, ?_⟩
    unfold U
    rw [← Finset.tsum_subtype]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun D => hA.mem_toFinset) fun D => valor T D.1).symm
  · have hA : {D : Diagrama | D.Valido ∧ D.Conexo ∧ D.marca ≠ none ∧ D.coste = j}.Finite :=
      hfin.subset fun D hD => ⟨hD.1, hD.2.1, hD.2.2.2⟩
    refine ⟨hA.toFinset, fun D => hA.mem_toFinset, ?_⟩
    unfold V
    rw [← Finset.tsum_subtype]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun D => hA.mem_toFinset) fun D => valor T D.1).symm

end ReinasCoste
