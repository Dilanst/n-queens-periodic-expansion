import ReinasCoste.GrafosMeta
import ReinasCoste.Coste

/-!
# El cobro de extremos (L2c)

Prueba de `LeyCobro`: 2k ≥ Σ D_i + 3f − x_b + x_d, salvo en un grupo cerrado sin marca ni enlace del campo.

Los puertos de cobro son los de sitio o de nudo que están en un enlace del campo o emparejados con la marca;
hay a lo sumo 2k − x_d + x_b. Cada grupo se queda con los puertos de cobro de sus sitios y de los nudos
pegados sólo a él, y cada nudo libre con los suyos. Estos conjuntos son disjuntos y:

- un grupo de un solo sitio con b direcciones con vecina tiene al menos 3 − b: cada familia sin vecina da
  su propio puerto o un puerto del campo del nudo al que va;
- un grupo sin vecinas tiene al menos uno: si no, sus vértices propios serían cerrados por los pares y, por
  la conexión, el diagrama sería un grupo cerrado sin marca ni enlace del campo;
- un nudo libre tiene al menos tres, todos de cobro.
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Los puertos de cobro -/

/-- Puertos del campo. -/
def cb_C (D : Diagrama) : Finset Puerto := D.Puertos.filter fun p => D.tipo p = .campo

/-- Puertos de sitio o de nudo en un enlace del campo o emparejados con la marca. -/
def cb_Z (D : Diagrama) : Finset Puerto :=
  D.Puertos.filter fun p => p ≠ .marca ∧ (D.tipo p = .campo ∨ D.par p = .marca)

/-- Hay a lo sumo 2k puertos del campo. -/
theorem cb_card_C {D : Diagrama} (hv : D.Valido) : (cb_C D).card ≤ 2 * D.k := by
  set C1 := D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden
  set C2 := D.Puertos.filter fun p => D.tipo p = .campo ∧ (D.par p).orden < p.orden
  have hk : D.k = C1.card := rfl
  have hsub : cb_C D ⊆ C1 ∪ C2 := by
    intro p hp
    rw [cb_C, mem_filter] at hp
    obtain ⟨-, -, hne, -⟩ := v_par hv hp.1
    have hord : p.orden ≠ (D.par p).orden := fun h => hne (orden_inj h).symm
    rcases Nat.lt_or_gt_of_ne hord with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp.1, hp.2, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp.1, hp.2, h⟩)
  have h21 : C2.card ≤ C1.card := by
    apply card_le_card_of_injOn D.par
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨hp', hpp, -, ht⟩ := v_par hv hp.1
      exact mem_filter.mpr ⟨hp', by rw [ht]; exact hp.2.1, by rw [hpp]; exact hp.2.2⟩
    · intro p hp p' hp' h
      have h1 := (v_par hv (mem_filter.mp (mem_coe.mp hp)).1).2.1
      have h2 := (v_par hv (mem_filter.mp (mem_coe.mp hp')).1).2.1
      rw [← h1, ← h2, h]
  calc (cb_C D).card ≤ (C1 ∪ C2).card := card_le_card hsub
    _ ≤ C1.card + C2.card := card_union_le _ _
    _ ≤ 2 * D.k := by omega

/-- Hay a lo sumo 2k − x_d + x_b puertos de cobro. -/
theorem cb_card_Z {D : Diagrama} (hv : D.Valido) : (cb_Z D).card + D.xd ≤ 2 * D.k + D.xb := by
  have hC := cb_card_C hv
  cases hm : D.marca with
  | none =>
    have hx := xb_xd_none hm
    have hmk : Puerto.marca ∉ D.Puertos := by rw [marca_mem, hm]; simp
    have hsub : cb_Z D ⊆ cb_C D := by
      intro p hp
      rw [cb_Z, mem_filter] at hp
      obtain ⟨hp1, -, ht | ht⟩ := hp
      · exact mem_filter.mpr ⟨hp1, ht⟩
      · exact absurd (ht ▸ (v_par hv hp1).1) hmk
    have := card_le_card hsub
    omega
  | some F =>
    have hmk : Puerto.marca ∈ D.Puertos := by rw [marca_mem, hm]; simp
    cases ht : D.tipo .marca with
    | identidad =>
      have hxb : D.xb = 1 := by simp [xb, hm, ht]
      have hxd : D.xd = 0 := by simp [xd, hm, ht]
      have hsub : cb_Z D ⊆ insert (D.par .marca) (cb_C D) := by
        intro p hp
        rw [cb_Z, mem_filter] at hp
        obtain ⟨hp1, -, ht' | ht'⟩ := hp
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hp1, ht'⟩)
        · rw [← ht', (v_par hv hp1).2.1]; exact mem_insert_self _ _
      have := (card_le_card hsub).trans (card_insert_le _ _)
      omega
    | campo =>
      have hxb : D.xb = 0 := by simp [xb, hm, ht]
      have hxd : D.xd = 1 := by simp [xd, hm, ht]
      have hsub : cb_Z D ⊆ (cb_C D).erase .marca := by
        intro p hp
        rw [cb_Z, mem_filter] at hp
        obtain ⟨hp1, hne, ht' | ht'⟩ := hp
        · exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hp1, ht'⟩⟩
        · refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hp1, ?_⟩⟩
          have h1 := (v_par hv hp1).2.2.2
          rw [ht', ht] at h1
          exact h1.symm
      have hmC : Puerto.marca ∈ cb_C D := mem_filter.mpr ⟨hmk, ht⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hmC] at h1
      have hpos : 0 < (cb_C D).card := card_pos.mpr ⟨_, hmC⟩
      omega

/-! ## Compañeros de los puertos en identidades -/

/-- El compañero de un puerto de sitio en una identidad: otro sitio unido, un nudo de la misma familia o la
marca. -/
theorem cb_parSitio {D : Diagrama} (hv : D.Valido) {i : ℕ} {F : Fam} (hp : Puerto.sitio i F ∈ D.Puertos)
    (ht : D.tipo (.sitio i F) = .identidad) :
    (∃ i', i' ≠ i ∧ D.par (.sitio i F) = .sitio i' F ∧ D.Unido F i i') ∨
    (∃ κ t, D.par (.sitio i F) = .nudo κ t ∧ D.fam κ = F) ∨ D.par (.sitio i F) = .marca := by
  obtain ⟨hpp, -, hne, htt⟩ := v_par hv hp
  obtain ⟨hfam, -⟩ := v_ident hv hp ht
  rw [sitio_mem] at hp
  cases hq : D.par (.sitio i F) with
  | sitio i' G =>
    rw [hq] at hpp hfam hne htt
    simp only [famP] at hfam
    subst hfam
    rw [sitio_mem] at hpp
    exact Or.inl ⟨i', fun h => hne (by rw [h]), rfl, hp.1, hpp.1, hp.2, hpp.2, ht, by rw [htt, ht],
      Or.inl hq⟩
  | nudo κ t =>
    rw [hq] at hfam
    exact Or.inr (Or.inl ⟨κ, t, rfl, hfam⟩)
  | marca => exact Or.inr (Or.inr rfl)

/-- El compañero de un puerto de nudo en una identidad: un sitio de la familia del nudo o la marca. -/
theorem cb_parNudo {D : Diagrama} (hv : D.Valido) {κ t : ℕ} (hp : Puerto.nudo κ t ∈ D.Puertos)
    (ht : D.tipo (.nudo κ t) = .identidad) :
    (∃ i, D.par (.nudo κ t) = .sitio i (D.fam κ) ∧ D.par (.sitio i (D.fam κ)) = .nudo κ t ∧
      i < D.q ∧ D.fam κ ∈ D.dirs i ∧ D.tipo (.sitio i (D.fam κ)) = .identidad) ∨
    D.par (.nudo κ t) = .marca := by
  obtain ⟨hpp, hppp, -, htt⟩ := v_par hv hp
  obtain ⟨hfam, hnn⟩ := v_ident hv hp ht
  cases hq : D.par (.nudo κ t) with
  | sitio i G =>
    rw [hq] at hpp hfam hppp htt
    simp only [famP] at hfam
    subst hfam
    rw [sitio_mem] at hpp
    exact Or.inl ⟨i, rfl, hppp, hpp.1, hpp.2, by rw [htt, ht]⟩
  | nudo κ' t' => exact absurd ⟨rfl, by rw [hq]; rfl⟩ hnn
  | marca => exact Or.inr rfl

/-! ## Nudos pegados a sitios -/

/-- El nudo `κ` está unido por una identidad al sitio `i`. -/
def cb_pegado (D : Diagrama) (κ i : ℕ) : Prop :=
  ∃ F t, i < D.q ∧ F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo κ t

/-- La identidad de un nudo con un sitio va en la familia del nudo. -/
theorem cb_pegado_fam {D : Diagrama} (hv : D.Valido) {κ i : ℕ} (h : cb_pegado D κ i) :
    ∃ t, i < D.q ∧ D.fam κ ∈ D.dirs i ∧ D.tipo (.sitio i (D.fam κ)) = .identidad ∧
      D.par (.sitio i (D.fam κ)) = .nudo κ t := by
  obtain ⟨F, t, hi, hF, ht, hpar⟩ := h
  have hp : Puerto.sitio i F ∈ D.Puertos := (sitio_mem D i F).mpr ⟨hi, hF⟩
  have hfam := (v_ident hv hp ht).1
  rw [hpar] at hfam
  simp only [famP] at hfam
  rw [hfam]
  exact ⟨t, hi, hF, ht, hpar⟩

/-- El nudo `κ` está pegado a algún sitio del grupo `g` y a ninguno fuera de él. -/
def cb_nudoDe (D : Diagrama) (g : Finset (Fin D.q)) (κ : ℕ) : Prop :=
  (∃ i ∈ g, cb_pegado D κ i) ∧ ∀ i : Fin D.q, cb_pegado D κ i → i ∈ g

/-- Los vértices propios de un grupo: sus sitios y los nudos pegados sólo a él. -/
def cb_enV (D : Diagrama) (g : Finset (Fin D.q)) : Vertice → Prop
  | .sitio i => ∃ j ∈ g, (j : ℕ) = i
  | .nudo κ => cb_nudoDe D g κ
  | .marca => False

open Classical in
/-- Los puertos de cobro de un grupo. -/
noncomputable def cb_T (D : Diagrama) (g : Finset (Fin D.q)) : Finset Puerto :=
  (cb_Z D).filter fun p => cb_enV D g p.vertice

/-- Los puertos de un nudo. -/
def cb_P (D : Diagrama) (κ : ℕ) : Finset Puerto := (range (D.puertos κ)).image (Puerto.nudo κ)

open Classical in
/-- Los nudos libres. -/
noncomputable def cb_libres (D : Diagrama) : Finset ℕ :=
  (range D.m).filter fun κ => ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧
      D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo κ t

/-- f cuenta los nudos libres. -/
theorem cb_f (D : Diagrama) : D.f = (cb_libres D).card := rfl

open Classical in
/-- Las familias en que un grupo está unido a otro. -/
noncomputable def cb_B (D : Diagrama) (g : Finset (Fin D.q)) : Finset Fam :=
  univ.filter fun F : Fam => ∃ i ∈ g, ∃ i' ∉ g, D.Unido F i i'

/-- b cuenta las familias con vecina. -/
theorem cb_b (D : Diagrama) (g : Finset (Fin D.q)) : D.b g = (cb_B D g).card := rfl

/-- Sin vecina en la familia `F`, lo unido a un sitio del grupo está en el grupo. -/
theorem cb_noUnido {D : Diagrama} {g : Finset (Fin D.q)} {F : Fam}
    (hF : ¬ ∃ i ∈ g, ∃ i' ∉ g, D.Unido F i i') {i : Fin D.q} (hi : i ∈ g) {i' : ℕ}
    (hu : D.Unido F i i') : ∃ j ∈ g, (j : ℕ) = i' := by
  by_contra h
  push_neg at h
  exact hF ⟨i, hi, ⟨i', hu.2.1⟩, fun hj => h _ hj rfl, hu⟩

/-- Los grupos que comparten un sitio son iguales. -/
theorem cb_grupo_eq {D : Diagrama} {g g' : Finset (Fin D.q)} (hg : g ∈ D.grupos) (hg' : g' ∈ D.grupos)
    {i : Fin D.q} (hi : i ∈ g) (hi' : i ∈ g') : g = g' := by
  unfold grupos at hg hg'
  obtain ⟨a, -, rfl⟩ := mem_image.mp hg
  obtain ⟨a', -, rfl⟩ := mem_image.mp hg'
  rw [clase_eq ((mem_clase D a i).mp hi), clase_eq ((mem_clase D a' i).mp hi')]

/-! ## Los nudos libres -/

/-- Los puertos de un nudo libre son de cobro. -/
theorem cb_P_sub {D : Diagrama} (hv : D.Valido) {κ : ℕ} (hκ : κ ∈ cb_libres D) : cb_P D κ ⊆ cb_Z D := by
  classical
  intro p hp
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  rw [mem_range] at ht
  obtain ⟨hκm, hlib⟩ := mem_filter.mp hκ
  rw [mem_range] at hκm
  have hpk : Puerto.nudo κ t ∈ D.Puertos := (nudo_mem D κ t).mpr ⟨hκm, ht⟩
  refine mem_filter.mpr ⟨hpk, by simp, ?_⟩
  cases htp : D.tipo (.nudo κ t) with
  | campo => exact Or.inl rfl
  | identidad =>
    rcases cb_parNudo hv hpk htp with ⟨i, -, hpar', hi, hFi, hti⟩ | hm
    · exact absurd ⟨i, D.fam κ, t, hi, hFi, hti, hpar'⟩ hlib
    · exact Or.inr hm

/-- Un nudo libre tiene al menos tres puertos. -/
theorem cb_P_card {D : Diagrama} (hv : D.Valido) {κ : ℕ} (hκ : κ ∈ cb_libres D) : 3 ≤ (cb_P D κ).card := by
  classical
  have hκm := mem_range.mp (mem_filter.mp hκ).1
  rw [cb_P, card_image_of_injective _ (fun a b h => by cases h; rfl), card_range]
  exact v_puertos hv hκm

/-- Nudos distintos tienen puertos distintos. -/
theorem cb_P_disj (D : Diagrama) {κ κ' : ℕ} (hne : κ ≠ κ') : Disjoint (cb_P D κ) (cb_P D κ') := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨t, -, rfl⟩ := mem_image.mp hp
  obtain ⟨t', -, h⟩ := mem_image.mp hp'
  cases h
  exact hne rfl

/-! ## Disjunción de los puertos de cobro de los grupos -/

/-- Grupos distintos tienen puertos de cobro distintos. -/
theorem cb_T_disj {D : Diagrama} {g g' : Finset (Fin D.q)} (hg : g ∈ D.grupos) (hg' : g' ∈ D.grupos)
    (hne : g ≠ g') : Disjoint (cb_T D g) (cb_T D g') := by
  classical
  rw [disjoint_left]
  intro p hp hp'
  have h1 := (mem_filter.mp hp).2
  have h2 := (mem_filter.mp hp').2
  obtain ⟨i, hi, hi'⟩ : ∃ i, i ∈ g ∧ i ∈ g' := by
    cases p with
    | sitio i F =>
      obtain ⟨j, hj, hji⟩ := h1
      obtain ⟨j', hj', hji'⟩ := h2
      have : j = j' := Fin.ext (hji.trans hji'.symm)
      exact ⟨j, hj, this ▸ hj'⟩
    | nudo κ t =>
      obtain ⟨⟨j, hj, hpeg⟩, -⟩ := h1
      exact ⟨j, hj, h2.2 j hpeg⟩
    | marca => exact h1.elim
  exact hne (cb_grupo_eq hg hg' hi hi')

/-- Los puertos de cobro de un grupo no son de un nudo libre. -/
theorem cb_TP_disj {D : Diagrama} (g : Finset (Fin D.q)) {κ : ℕ} (hκ : κ ∈ cb_libres D) :
    Disjoint (cb_T D g) (cb_P D κ) := by
  classical
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨t, -, rfl⟩ := mem_image.mp hp'
  obtain ⟨⟨i, -, F, t', hpeg⟩, -⟩ := (mem_filter.mp hp).2
  exact (mem_filter.mp hκ).2 ⟨i, F, t', hpeg⟩

/-! ## Grupos de un solo sitio -/

open Classical in
/-- Un puerto del campo del nudo `κ`, si lo hay. -/
noncomputable def cb_campoDe (D : Diagrama) (κ : ℕ) : Puerto :=
  if h : ∃ t, t < D.puertos κ ∧ D.tipo (.nudo κ t) = .campo then .nudo κ h.choose else .nudo κ 0

/-- `cb_campoDe` da siempre un puerto del nudo. -/
theorem cb_campoDe_nudo (D : Diagrama) (κ : ℕ) : ∃ t, cb_campoDe D κ = .nudo κ t := by
  unfold cb_campoDe
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Si el nudo tiene un puerto del campo, `cb_campoDe` da uno. -/
theorem cb_campoDe_spec (D : Diagrama) (κ : ℕ) (h : ∃ t, t < D.puertos κ ∧ D.tipo (.nudo κ t) = .campo) :
    ∃ t, cb_campoDe D κ = .nudo κ t ∧ t < D.puertos κ ∧ D.tipo (.nudo κ t) = .campo := by
  unfold cb_campoDe
  rw [dif_pos h]
  exact ⟨_, rfl, h.choose_spec⟩

/-- Un nudo cuyos puertos distintos de `t` están en el campo o con la marca tiene un puerto del campo. -/
theorem cb_hayCampo {D : Diagrama} (hv : D.Valido) {κ : ℕ} (hκ : κ < D.m) (t : ℕ)
    (h : ∀ t', t' < D.puertos κ → t' ≠ t → D.tipo (.nudo κ t') = .identidad →
      D.par (.nudo κ t') = .marca) :
    ∃ t', t' < D.puertos κ ∧ D.tipo (.nudo κ t') = .campo := by
  by_contra hno
  push_neg at hno
  have h3 := v_puertos hv hκ
  have key : ∀ a, a < 3 → a ≠ t → D.par (.nudo κ a) = .marca := by
    intro a ha hat
    apply h a (by omega) hat
    have := hno a (by omega)
    cases hh : D.tipo (.nudo κ a)
    · rfl
    · exact absurd hh this
  have inv : ∀ a, a < 3 → D.par (D.par (.nudo κ a)) = .nudo κ a := fun a ha =>
    (v_par hv ((nudo_mem D κ a).mpr ⟨hκ, by omega⟩)).2.1
  obtain ⟨a, b, ha, hb, hat, hbt, hab⟩ : ∃ a b, a < 3 ∧ b < 3 ∧ a ≠ t ∧ b ≠ t ∧ a ≠ b := by
    rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h | h | h
    · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
  have e1 := inv a ha
  have e2 := inv b hb
  rw [key a ha hat] at e1
  rw [key b hb hbt, e1] at e2
  injection e2 with _ e3
  exact hab e3

/-- Una familia sin vecina de un sitio solo, fuera de los puertos de cobro, va a un nudo pegado sólo a ese
sitio y con un puerto del campo. -/
theorem cb_soloNudo {D : Diagrama} (hv : D.Valido) {s : Fin D.q} {F : Fam} (hF : F ∈ D.dirs s)
    (hB : ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido F i i')
    (hZ : Puerto.sitio s F ∉ cb_Z D) :
    ∃ κ t, D.par (.sitio s F) = .nudo κ t ∧ D.fam κ = F ∧ κ < D.m ∧ cb_nudoDe D {s} κ ∧
      ∃ t', t' < D.puertos κ ∧ D.tipo (.nudo κ t') = .campo := by
  have hp : Puerto.sitio s F ∈ D.Puertos := (sitio_mem D s F).mpr ⟨s.2, hF⟩
  have hZ' : D.tipo (.sitio s F) = .identidad ∧ D.par (.sitio s F) ≠ .marca := by
    simp only [cb_Z, mem_filter, not_and, not_or] at hZ
    obtain ⟨h1, h2⟩ := hZ hp (by simp)
    refine ⟨?_, h2⟩
    cases h : D.tipo (.sitio s F)
    · rfl
    · exact absurd h h1
  have hsolo : ∀ i' : ℕ, D.Unido F s i' → i' = s := by
    intro i' hu
    obtain ⟨j, hj, hji⟩ := cb_noUnido hB (mem_singleton_self s) hu
    rw [mem_singleton] at hj
    rw [← hji, hj]
  rcases cb_parSitio hv hp hZ'.1 with ⟨i', hne, -, hu⟩ | ⟨κ, t, hpar, hfam⟩ | hm
  · exact absurd (hsolo i' hu) hne
  · have hpk : Puerto.nudo κ t ∈ D.Puertos := hpar ▸ (v_par hv hp).1
    have hκ : κ < D.m := ((nudo_mem D κ t).mp hpk).1
    have hpeg : ∀ i t', i < D.q → D.fam κ ∈ D.dirs i → D.tipo (.sitio i (D.fam κ)) = .identidad →
        D.par (.sitio i (D.fam κ)) = .nudo κ t' → i = s ∧ t' = t := by
      intro i t' hi hFi hti hpi
      rw [hfam] at hFi hti hpi
      have hu : D.Unido F s i := ⟨s.2, hi, hF, hFi, hZ'.1, hti, Or.inr ⟨κ, t, t', hpar, hpi⟩⟩
      have his := hsolo i hu
      subst his
      rw [hpar] at hpi
      injection hpi with _ e
      exact ⟨rfl, e.symm⟩
    refine ⟨κ, t, hpar, hfam, hκ, ⟨⟨s, mem_singleton_self s, F, t, s.2, hF, hZ'.1, hpar⟩, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨t', hi', hFi, hti, hpi⟩ := cb_pegado_fam hv hi
      rw [mem_singleton]
      exact Fin.ext (hpeg i t' hi' hFi hti hpi).1
    · apply cb_hayCampo hv hκ t
      intro t' ht' hne hti
      rcases cb_parNudo hv ((nudo_mem D κ t').mpr ⟨hκ, ht'⟩) hti with ⟨i, -, hpi, hi, hFi, hti'⟩ | hm
      · exact absurd (hpeg i t' hi hFi hti' hpi).2 hne
      · exact hm
  · exact absurd hm hZ'.2

/-- El nudo de un puerto de nudo. -/
def cb_idx : Puerto → ℕ
  | .nudo κ _ => κ
  | _ => 0

/-- La imagen de una familia sin vecina de un sitio solo: su puerto, o un puerto del campo de su nudo. -/
noncomputable def cb_fi (D : Diagrama) (s : ℕ) (F : Fam) : Puerto :=
  if Puerto.sitio s F ∈ cb_Z D then .sitio s F else cb_campoDe D (cb_idx (D.par (.sitio s F)))

/-- La imagen de una familia sin vecina es un puerto de cobro del grupo. -/
theorem cb_fi_mem {D : Diagrama} (hv : D.Valido) {s : Fin D.q} {F : Fam} (hF : F ∈ D.dirs s)
    (hB : ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido F i i') :
    cb_fi D s F ∈ cb_T D {s} := by
  classical
  unfold cb_fi
  split_ifs with hZ
  · exact mem_filter.mpr ⟨hZ, s, mem_singleton_self s, rfl⟩
  · obtain ⟨κ, t, hpar, -, hκ, hde, hcampo⟩ := cb_soloNudo hv hF hB hZ
    rw [hpar]
    obtain ⟨t0, he, ht0, htc⟩ := cb_campoDe_spec D κ hcampo
    simp only [cb_idx]
    rw [he]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(nudo_mem D κ t0).mpr ⟨hκ, ht0⟩, by simp, Or.inl htc⟩, hde⟩

/-- Familias sin vecina distintas tienen imágenes distintas. -/
theorem cb_fi_inj {D : Diagrama} (hv : D.Valido) {s : Fin D.q} {F F' : Fam} (hF : F ∈ D.dirs s)
    (hF' : F' ∈ D.dirs s)
    (hB : ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido F i i')
    (hB' : ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido F' i i')
    (h : cb_fi D s F = cb_fi D s F') : F = F' := by
  unfold cb_fi at h
  split_ifs at h with h1 h2 h2
  · injection h
  · obtain ⟨u, hu⟩ := cb_campoDe_nudo D (cb_idx (D.par (.sitio s F')))
    rw [hu] at h
    cases h
  · obtain ⟨u, hu⟩ := cb_campoDe_nudo D (cb_idx (D.par (.sitio s F)))
    rw [hu] at h
    cases h
  · obtain ⟨κ, t, hpar, hfam, -⟩ := cb_soloNudo hv hF hB h1
    obtain ⟨κ', t', hpar', hfam', -⟩ := cb_soloNudo hv hF' hB' h2
    rw [hpar, hpar'] at h
    simp only [cb_idx] at h
    obtain ⟨u, hu⟩ := cb_campoDe_nudo D κ
    obtain ⟨u', hu'⟩ := cb_campoDe_nudo D κ'
    rw [hu, hu'] at h
    injection h with hκ
    rw [← hfam, ← hfam', hκ]

/-- Un grupo de un solo sitio tiene al menos 3 − b puertos de cobro. -/
theorem cb_uno {D : Diagrama} (hv : D.Valido) {g : Finset (Fin D.q)} (hg : g.card = 1) :
    (3 : ℤ) - D.b g ≤ (cb_T D g).card := by
  classical
  obtain ⟨s, rfl⟩ := card_eq_one.mp hg
  have hb := cb_b D {s}
  have h3 : 3 ≤ (D.dirs s).card := by rcases v_card hv s.2 with h | h <;> omega
  have hsd := le_card_sdiff (cb_B D {s}) (D.dirs s)
  have hnB : ∀ F, F ∉ cb_B D {s} →
      ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido F i i' :=
    fun F hF h => hF (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hinj : (D.dirs s \ cb_B D {s}).card ≤ (cb_T D {s}).card := by
    apply card_le_card_of_injOn (cb_fi D s)
    · intro F hF
      rw [mem_sdiff] at hF
      exact cb_fi_mem hv hF.1 (hnB F hF.2)
    · intro F hF F' hF' h
      rw [mem_coe, mem_sdiff] at hF hF'
      exact cb_fi_inj hv hF.1 hF'.1 (hnB F hF.2) (hnB F' hF'.2) h
  omega

/-! ## Grupos sin vecinas -/

/-- Sin vecinas, una identidad que no va a la marca no sale de los vértices propios del grupo. -/
theorem cb_cierre {D : Diagrama} (hv : D.Valido) {g : Finset (Fin D.q)}
    (hB : ∀ F, ¬ ∃ i ∈ g, ∃ i' ∉ g, D.Unido F i i') {p : Puerto} (hp : p ∈ D.Puertos)
    (hpv : cb_enV D g p.vertice) (ht : D.tipo p = .identidad) (hm : D.par p ≠ .marca) :
    cb_enV D g (D.par p).vertice := by
  cases p with
  | sitio i F =>
    obtain ⟨j, hj, rfl⟩ := hpv
    have hFj := ((sitio_mem D j F).mp hp).2
    rcases cb_parSitio hv hp ht with ⟨i', -, hpar, hu⟩ | ⟨κ, t, hpar, hfam⟩ | hpm
    · rw [hpar]
      exact cb_noUnido (hB F) hj hu
    · rw [hpar]
      refine ⟨⟨j, hj, F, t, j.2, hFj, ht, hpar⟩, fun i hi => ?_⟩
      obtain ⟨t', hi', hFi, hti, hpi⟩ := cb_pegado_fam hv hi
      rw [hfam] at hFi hti hpi
      by_contra hig
      exact hB F ⟨j, hj, i, hig, ⟨j.2, hi', hFj, hFi, ht, hti, Or.inr ⟨κ, t, t', hpar, hpi⟩⟩⟩
    · exact absurd hpm hm
  | nudo κ t =>
    rcases cb_parNudo hv hp ht with ⟨i, hpar, hpar', hi, hFi, hti⟩ | hpm
    · rw [hpar]
      exact ⟨⟨i, hi⟩, hpv.2 ⟨i, hi⟩ ⟨D.fam κ, t, hi, hFi, hti, hpar'⟩, rfl⟩
    · exact absurd hpm hm
  | marca => exact hpv.elim

/-- Un grupo sin vecinas tiene un puerto de cobro, salvo en la excepción. -/
theorem cb_varios {D : Diagrama} (hv : D.Valido) (hc : D.Conexo)
    (hexc : ¬ (D.p = 1 ∧ D.k = 0 ∧ D.marca = none)) {g : Finset (Fin D.q)} (hg : g ∈ D.grupos)
    (hb : D.b g = 0) : (cb_T D g).Nonempty := by
  classical
  have hB : ∀ F, ¬ ∃ i ∈ g, ∃ i' ∉ g, D.Unido F i i' := by
    intro F hF
    have : 0 < (cb_B D g).card := card_pos.mpr ⟨F, mem_filter.mpr ⟨mem_univ _, hF⟩⟩
    rw [cb_b] at hb
    omega
  have hdirs : ∀ a : Fin D.q, (D.dirs a).Nonempty := fun a =>
    card_pos.mp (by rcases v_card hv a.2 with h | h <;> omega)
  by_contra hne
  have hno : ∀ p ∈ D.Puertos, cb_enV D g p.vertice → D.tipo p = .identidad ∧ D.par p ≠ .marca := by
    intro p hp hpv
    have hpm : p ≠ .marca := by
      rintro rfl
      exact hpv
    have hZ : p ∉ cb_Z D := fun hz => hne ⟨p, mem_filter.mpr ⟨hz, hpv⟩⟩
    simp only [cb_Z, mem_filter, not_and, not_or] at hZ
    obtain ⟨h1, h2⟩ := hZ hp hpm
    refine ⟨?_, h2⟩
    cases h : D.tipo p
    · rfl
    · exact absurd h h1
  have hcl : ∀ p ∈ D.Puertos, p.vertice ∈ {v | cb_enV D g v} →
      (D.par p).vertice ∈ {v | cb_enV D g v} := by
    intro p hp hpv
    obtain ⟨ht, hm⟩ := hno p hp hpv
    exact cb_cierre hv hB hp hpv ht hm
  have hex : ∃ p ∈ D.Puertos, p.vertice ∈ {v | cb_enV D g v} := by
    unfold grupos at hg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hg
    obtain ⟨F, hF⟩ := hdirs a
    exact ⟨.sitio a F, (sitio_mem D a F).mpr ⟨a.2, hF⟩, a, (mem_clase D a a).mpr (mismo_refl D a), rfl⟩
  have hall := hc.2 _ hcl hex
  have hmk : D.marca = none := by
    cases h : D.marca with
    | none => rfl
    | some F => exact (hall .marca ((marca_mem D).mpr (by simp [h]))).elim
  have hsit : ∀ a : Fin D.q, a ∈ g := by
    intro a
    obtain ⟨F, hF⟩ := hdirs a
    obtain ⟨j, hj, hja⟩ := hall (.sitio a F) ((sitio_mem D a F).mpr ⟨a.2, hF⟩)
    rwa [← Fin.ext hja]
  have hp1 : D.p = 1 := by
    have hgr : D.grupos = {g} := by
      ext g'
      rw [mem_singleton]
      constructor
      · intro hg'
        obtain ⟨a, -, rfl⟩ := mem_image.mp hg'
        exact cb_grupo_eq hg' hg ((mem_clase D a a).mpr (mismo_refl D a)) (hsit a)
      · rintro rfl
        exact hg
    unfold p
    rw [hgr, card_singleton]
  have hk : D.k ≠ 0 := fun hk => hexc ⟨hp1, hk, hmk⟩
  obtain ⟨p0, hp0⟩ := card_pos.mp (Nat.pos_of_ne_zero hk)
  obtain ⟨hp0P, hp0c, -⟩ := mem_filter.mp hp0
  have hp0m : p0 ≠ .marca := by
    rintro rfl
    rw [marca_mem, hmk] at hp0P
    exact absurd hp0P (by simp)
  exact hne ⟨p0, mem_filter.mpr ⟨mem_filter.mpr ⟨hp0P, hp0m, Or.inl hp0c⟩, hall p0 hp0P⟩⟩

/-! ## El cobro -/

/-- Cada grupo tiene al menos tantos puertos de cobro como salidas. -/
theorem cb_salidas {D : Diagrama} (hv : D.Valido) (hc : D.Conexo)
    (hexc : ¬ (D.p = 1 ∧ D.k = 0 ∧ D.marca = none)) {g : Finset (Fin D.q)} (hg : g ∈ D.grupos) :
    ReinasPF.salidas g.card (D.b g) ≤ (cb_T D g).card := by
  unfold ReinasPF.salidas
  split_ifs with h1 h2
  · have := cb_uno hv h1
    exact max_le (by omega) (by positivity)
  · have := card_pos.mpr (cb_varios hv hc hexc hg h2)
    omega
  · positivity

/-- L2c: el cobro de extremos. -/
theorem cobro : LeyCobro := by
  classical
  intro D hv hc hexc
  have hS : ∑ g ∈ D.grupos, ReinasPF.salidas g.card (D.b g) ≤ ∑ g ∈ D.grupos, ((cb_T D g).card : ℤ) :=
    sum_le_sum fun g hg => cb_salidas hv hc hexc hg
  have hT : ∑ g ∈ D.grupos, (cb_T D g).card = (D.grupos.biUnion (cb_T D)).card :=
    (card_biUnion fun g hg g' hg' hne => cb_T_disj (mem_coe.mp hg) (mem_coe.mp hg') hne).symm
  have hL : 3 * D.f ≤ ((cb_libres D).biUnion (cb_P D)).card := by
    rw [card_biUnion fun κ _ κ' _ hne => cb_P_disj D hne, cb_f, mul_comm]
    have := card_nsmul_le_sum (cb_libres D) (fun κ => (cb_P D κ).card) 3 fun κ hκ => cb_P_card hv hκ
    rwa [smul_eq_mul] at this
  have hdisj : Disjoint (D.grupos.biUnion (cb_T D)) ((cb_libres D).biUnion (cb_P D)) := by
    rw [disjoint_biUnion_left]
    intro g _
    rw [disjoint_biUnion_right]
    intro κ hκ
    exact cb_TP_disj g hκ
  have hsub : D.grupos.biUnion (cb_T D) ∪ (cb_libres D).biUnion (cb_P D) ⊆ cb_Z D := by
    apply union_subset
    · exact biUnion_subset.mpr fun g _ => filter_subset _ _
    · exact biUnion_subset.mpr fun κ hκ => cb_P_sub hv hκ
  have hU := card_union_of_disjoint hdisj
  have hZ := card_le_card hsub
  have hZ2 := cb_card_Z hv
  have hT' : ∑ g ∈ D.grupos, ((cb_T D g).card : ℤ) = ((D.grupos.biUnion (cb_T D)).card : ℤ) := by
    rw [← hT]
    push_cast
    rfl
  omega

end ReinasCoste
