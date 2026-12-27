import ReinasTercero.FormaDos

/-! # `LeyForma`, 4: dos grupos en una línea con dos enlaces

El coste da rango q - 1 y la cota de rango, 2(q - 2) + 1: luego q = 2. Cada sitio tiene al menos dos puertos
fuera de la línea común y cada uno gasta un extremo de enlace, el suyo o el elegido en su nudo. Un nudo gastaría
otro más, y sólo hay cuatro extremos: ni nudos ni cuartos puertos. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama
noncomputable section

variable {D : Diagrama} {s t : Fin D.q} {F : Fam}

theorem fo_unidoVuelta (hv : D.Valido) {i j : ℕ} (h : D.Unido F i j) : D.Unido F j i := by
  obtain ⟨hi,hj,hFi,hFj,hti,htj,h⟩ := h
  refine ⟨hj,hi,hFj,hFi,htj,hti,?_⟩
  rcases h with h | ⟨κ,a,b,ha,hb⟩
  · refine Or.inl ?_
    rw [← h]
    exact (v_par hv ((sitio_mem D i F).mpr ⟨hi,hFi⟩)).2.1
  · exact Or.inr ⟨κ,b,a,hb,ha⟩

/-- Un enlace entre los dos grupos viene de una identidad entre ellos. -/
theorem fo_cruza (hv : D.Valido) (hn : ¬ D.Mismo s t) (hcub : ∀ i, D.Mismo s i ∨ D.Mismo t i)
    (hF : fo_E D F s t) : ∃ i j : Fin D.q, D.Unido F i j ∧ D.Mismo s i ∧ D.Mismo t j := by
  classical
  by_contra hno
  push_neg at hno
  have hG : ∀ (G : Fam) (i j : Fin D.q), D.Unido G i j → D.Mismo s i → ¬ D.Mismo t j := by
    intro G i j hu hi hj
    have := fo_E_unica hn hF (fo_E_lleva (mismo_symm hi) (mismo_symm hj) (fo_E_unido hu))
    subst this
    exact hno i j hu hi hj
  have hcum : Cumple D fun i => if D.Mismo s i then (0,0) else (1,2) := by
    intro G i j hu
    rcases hcub i with hi | hi <;> rcases hcub j with hj | hj
    · simp only [if_pos hi,if_pos hj]
    · exact absurd hj (hG G i j hu hi)
    · exact absurd hi (hG G j i (fo_unidoVuelta hv hu) hj)
    · have ni : ¬ D.Mismo s i := fun h => hn (mismo_trans h (mismo_symm hi))
      have nj : ¬ D.Mismo s j := fun h => hn (mismo_trans h (mismo_symm hj))
      simp only [if_neg ni,if_neg nj]
  have h := fo_cumple.mp hcum F s t hF
  simp only [if_pos (mismo_refl D s),if_neg hn] at h
  cases F <;> simp [idx] at h

/-- Con dos grupos en una línea y dos enlaces hay dos sitios. -/
theorem fo_dosSitios (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 2)
    (hn : ¬ D.Mismo s t) (hcub : ∀ i, D.Mismo s i ∨ D.Mismo t i) (hF : fo_E D F s t) (hk : D.k = 2) :
    D.q = 2 := by
  classical
  obtain ⟨hf,hm⟩ := fo_dos hv hc h1 hp
  obtain ⟨i,j,hu,hi,hj⟩ := fo_cruza hv hn hcub hF
  have huno : ∀ g ∈ D.grupos, D.b g = 1 := by
    intro g hg
    have hle := fo_direcciones hg
    have hpos : 0 < D.b g := by
      obtain ⟨a,-,rfl⟩ := mem_image.mp hg
      rw [cb_b]
      refine card_pos.mpr ⟨F,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rcases hcub a with ha | ha
      · exact ⟨i,(mem_clase D a i).mpr (mismo_trans (mismo_symm ha) hi),j,
          fun h => hn (mismo_trans ha (mismo_trans ((mem_clase D a j).mp h) (mismo_symm hj))),hu⟩
      · exact ⟨j,(mem_clase D a j).mpr (mismo_trans (mismo_symm ha) hj),i,
          fun h => hn (mismo_symm (mismo_trans ha (mismo_trans ((mem_clase D a i).mp h) (mismo_symm hi)))),
          fo_unidoVuelta hv hu⟩
    omega
  have hR := ReinasCoste.rango D hv hc
  have hgr : D.grupos.card = 2 := hp
  rw [sum_congr rfl fun g hg => by rw [huno g hg],sum_const,hgr,hp] at hR
  have hx := (xb_xd_none hm).1
  have hle := p_le D
  unfold coste at h1
  rw [hf,hk,hx] at h1
  simp only [ReinasPF.mu20,nsmul_eq_mul] at hR
  push_cast at hR h1
  omega

/-! ## Dos sitios unidos en una línea -/

/-- Los puertos de cobro de un sitio, fuera de la línea común. -/
def fo_W (D : Diagrama) (F : Fam) (s : Fin D.q) : Finset Puerto := ((D.dirs s).erase F).image (cb_fi D s)

/-- Fuera de la línea común un sitio no tiene vecina. -/
theorem fo_sinVecina (hdos : ∀ i : Fin D.q, i = s ∨ i = t) (hn : ¬ D.Mismo s t) (hF : fo_E D F s t)
    {G : Fam} (hG : G ≠ F) :
    ¬ ∃ i ∈ ({s} : Finset (Fin D.q)), ∃ i' ∉ ({s} : Finset (Fin D.q)), D.Unido G i i' := by
  rintro ⟨i,hi,j,hj,hu⟩
  rw [mem_singleton] at hi hj
  subst hi
  obtain rfl := (hdos j).resolve_left hj
  exact hG (fo_E_unica hn (fo_E_unido hu) hF)

theorem fo_W_sub (hv : D.Valido) (hdos : ∀ i : Fin D.q, i = s ∨ i = t) (hn : ¬ D.Mismo s t)
    (hF : fo_E D F s t) : fo_W D F s ⊆ cb_T D {s} := by
  intro p hp
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hp
  rw [mem_erase] at hG
  exact cb_fi_mem hv hG.2 (fo_sinVecina hdos hn hF hG.1)

theorem fo_W_card (hv : D.Valido) (hdos : ∀ i : Fin D.q, i = s ∨ i = t) (hn : ¬ D.Mismo s t)
    (hF : fo_E D F s t) : (fo_W D F s).card = ((D.dirs s).erase F).card := by
  refine card_image_of_injOn fun G hG G' hG' h => ?_
  rw [mem_coe,mem_erase] at hG hG'
  exact cb_fi_inj hv hG.2 hG'.2 (fo_sinVecina hdos hn hF hG.1) (fo_sinVecina hdos hn hF hG'.1) h

/-- Un puerto de nudo que se cobra por un sitio es el elegido, y su nudo no está en la línea común. -/
theorem fo_W_nudo (hv : D.Valido) (hdos : ∀ i : Fin D.q, i = s ∨ i = t) (hn : ¬ D.Mismo s t)
    (hF : fo_E D F s t) {κ a : ℕ} (h : Puerto.nudo κ a ∈ fo_W D F s) :
    cb_campoDe D κ = .nudo κ a ∧ D.fam κ ≠ F := by
  obtain ⟨G,hG,h⟩ := mem_image.mp h
  rw [mem_erase] at hG
  unfold cb_fi at h
  split_ifs at h with hZ
  obtain ⟨κ',b,hpar,hfam,-⟩ := cb_soloNudo hv hG.2 (fo_sinVecina hdos hn hF hG.1) hZ
  rw [hpar] at h
  simp only [cb_idx] at h
  obtain ⟨u,hu⟩ := cb_campoDe_nudo D κ'
  have e := h
  rw [hu] at e
  injection e with e1 _
  subst e1
  exact ⟨h,by rw [hfam]; exact hG.1⟩

/-- Todo nudo tiene un extremo de enlace que no se cobra por ningún sitio. -/
theorem fo_sobra (hv : D.Valido) (hm : D.marca = none) (hst : (s:ℕ) < 2 ∧ (t:ℕ) < 2 ∧ (s:ℕ) ≠ t)
    (hq : D.q = 2) (hn : ¬ D.Mismo s t) (hF : fo_E D F s t) {κ : ℕ} (hκ : κ < D.m) :
    ∃ a, Puerto.nudo κ a ∈ cb_Z D ∧ (cb_campoDe D κ ≠ .nudo κ a ∨ D.fam κ = F) := by
  have h3 := v_puertos hv hκ
  have hmem (a : ℕ) (ha : a < 3) : Puerto.nudo κ a ∈ D.Puertos := (nudo_mem D κ a).mpr ⟨hκ,by omega⟩
  have hZ (a : ℕ) (ha : a < 3) (h : D.tipo (.nudo κ a) = .campo) : Puerto.nudo κ a ∈ cb_Z D :=
    mem_filter.mpr ⟨hmem a ha,by simp,Or.inl h⟩
  have hsit (a : ℕ) (ha : a < 3) (h : D.tipo (.nudo κ a) ≠ .campo) : ∃ i, i < 2 ∧ D.fam κ ∈ D.dirs i ∧
      D.tipo (.sitio i (D.fam κ)) = .identidad ∧ D.par (.sitio i (D.fam κ)) = .nudo κ a := by
    have ht : D.tipo (.nudo κ a) = .identidad := by cases hh : D.tipo (.nudo κ a) <;> simp_all
    rcases cb_parNudo hv (hmem a ha) ht with ⟨i,-,hp,hi,hd,hti⟩ | h
    · exact ⟨i,by omega,hd,hti,hp⟩
    · have := (v_par hv (hmem a ha)).1
      rw [h,marca_mem,hm] at this
      simp at this
  have hdist (a b i j : ℕ) (hab : a ≠ b) (ha : D.par (.sitio i (D.fam κ)) = .nudo κ a)
      (hb : D.par (.sitio j (D.fam κ)) = .nudo κ b) : i ≠ j := by
    rintro rfl
    rw [ha] at hb
    injection hb with _ e
    exact hab e
  by_cases hf : D.fam κ = F
  · by_contra hno
    push_neg at hno
    have hnc (a : ℕ) (ha : a < 3) : D.tipo (.nudo κ a) ≠ .campo := fun h => (hno a (hZ a ha h)).2 hf
    obtain ⟨i,hi,-,-,h0⟩ := hsit 0 (by omega) (hnc 0 (by omega))
    obtain ⟨j,hj,-,-,h1⟩ := hsit 1 (by omega) (hnc 1 (by omega))
    obtain ⟨l,hl,-,-,h2⟩ := hsit 2 (by omega) (hnc 2 (by omega))
    have e1 := hdist 0 1 i j (by omega) h0 h1
    have e2 := hdist 0 2 i l (by omega) h0 h2
    have e3 := hdist 1 2 j l (by omega) h1 h2
    omega
  · have hpar (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
        D.tipo (.nudo κ a) = .campo ∨ D.tipo (.nudo κ b) = .campo := by
      by_contra hno
      push_neg at hno
      obtain ⟨i,hi,hdi,hti,hpi⟩ := hsit a ha hno.1
      obtain ⟨j,hj,hdj,htj,hpj⟩ := hsit b hb hno.2
      have hij := hdist a b i j hab hpi hpj
      have hu : D.Unido (D.fam κ) i j := ⟨by omega,by omega,hdi,hdj,hti,htj,Or.inr ⟨κ,a,b,hpi,hpj⟩⟩
      have hE : fo_E D (D.fam κ) s t := by
        rcases (show (i = s ∧ j = t) ∨ (i = t ∧ j = s) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact fo_E_unido hu
        · exact fo_E_vuelta (fo_E_unido hu)
      exact hf (fo_E_unica hn hE hF)
    have hele (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) (hca : D.tipo (.nudo κ a) = .campo)
        (hcb : D.tipo (.nudo κ b) = .campo) :
        ∃ a, Puerto.nudo κ a ∈ cb_Z D ∧ (cb_campoDe D κ ≠ .nudo κ a ∨ D.fam κ = F) := by
      by_cases h : cb_campoDe D κ = .nudo κ a
      · refine ⟨b,hZ b hb hcb,Or.inl ?_⟩
        rw [h]
        intro e
        injection e with _ e
        exact hab e
      · exact ⟨a,hZ a ha hca,Or.inl h⟩
    rcases hpar 0 1 (by omega) (by omega) (by omega) with h | h
    · rcases hpar 1 2 (by omega) (by omega) (by omega) with h' | h'
      · exact hele 0 1 (by omega) (by omega) (by omega) h h'
      · exact hele 0 2 (by omega) (by omega) (by omega) h h'
    · rcases hpar 0 2 (by omega) (by omega) (by omega) with h' | h'
      · exact hele 0 1 (by omega) (by omega) (by omega) h' h
      · exact hele 1 2 (by omega) (by omega) (by omega) h h'

/-- Dos grupos en una línea con dos enlaces: dos sitios de tres puertos, sin nudos. -/
theorem fo_dosEnlaces (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 2)
    (hn : ¬ D.Mismo s t) (hcub : ∀ i, D.Mismo s i ∨ D.Mismo t i) (F : Fam) (hF : fo_E D F s t)
    (hk : D.k = 2) : D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3 := by
  classical
  have hq := fo_dosSitios hv hc h1 hp hn hcub hF hk
  have hm := (fo_dos hv hc h1 hp).2
  have hne : (s:ℕ) ≠ t := fun h => hn (by rw [Fin.ext h]; exact mismo_refl D t)
  have hs := s.isLt
  have ht := t.isLt
  have hdos (i : Fin D.q) : i = s ∨ i = t := by
    have := i.isLt
    rcases (show (i:ℕ) = s ∨ (i:ℕ) = t by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hdos' (i : Fin D.q) : i = t ∨ i = s := (hdos i).symm
  have hn' : ¬ D.Mismo t s := fun h => hn (mismo_symm h)
  have hF' := fo_E_vuelta hF
  have hsolo : ({s} : Finset (Fin D.q)) ∈ D.grupos ∧ ({t} : Finset (Fin D.q)) ∈ D.grupos := by
    constructor
    · refine mem_image.mpr ⟨s,mem_univ _,?_⟩
      ext a
      rw [mem_clase,mem_singleton]
      exact ⟨fun h => (hdos a).resolve_right fun e => hn (e ▸ h),fun h => h ▸ mismo_refl D s⟩
    · refine mem_image.mpr ⟨t,mem_univ _,?_⟩
      ext a
      rw [mem_clase,mem_singleton]
      exact ⟨fun h => (hdos a).resolve_left fun e => hn' (e ▸ h),fun h => h ▸ mismo_refl D t⟩
  have hsub := fo_W_sub hv hdos hn hF
  have hsub' := fo_W_sub hv hdos' hn' hF'
  have hdis : Disjoint (fo_W D F s) (fo_W D F t) :=
    disjoint_of_subset_left hsub (disjoint_of_subset_right hsub'
      (cb_T_disj hsolo.1 hsolo.2 fun h => hne (congrArg Fin.val (singleton_injective h))))
  have hU : fo_W D F s ∪ fo_W D F t ⊆ cb_Z D :=
    union_subset (hsub.trans (filter_subset _ _)) (hsub'.trans (filter_subset _ _))
  have hZ := cb_card_Z hv
  rw [(xb_xd_none hm).1,(xb_xd_none hm).2,hk] at hZ
  have hcard := card_union_of_disjoint hdis
  rw [fo_W_card hv hdos hn hF,fo_W_card hv hdos' hn' hF'] at hcard
  have hes := pred_card_le_card_erase (s := D.dirs s) (a := F)
  have het := pred_card_le_card_erase (s := D.dirs t) (a := F)
  have h3s : 3 ≤ (D.dirs s).card := by rcases v_card hv hs with h | h <;> omega
  have h3t : 3 ≤ (D.dirs t).card := by rcases v_card hv ht with h | h <;> omega
  have hle := card_le_card hU
  refine ⟨hq,?_,fun i hi => ?_⟩
  · by_contra hm0
    obtain ⟨a,haZ,ha⟩ := fo_sobra (κ := 0) hv hm ⟨by omega,by omega,hne⟩ hq hn hF (Nat.pos_of_ne_zero hm0)
    have hno : Puerto.nudo 0 a ∉ fo_W D F s ∪ fo_W D F t := by
      intro h
      rcases mem_union.mp h with h | h
      · have := fo_W_nudo hv hdos hn hF h
        exact ha.elim (fun h => h this.1) this.2
      · have := fo_W_nudo hv hdos' hn' hF' h
        exact ha.elim (fun h => h this.1) this.2
    have := card_le_card (insert_subset haZ hU)
    rw [card_insert_of_not_mem hno] at this
    omega
  · rcases (show i = s ∨ i = t by omega) with rfl | rfl <;> omega

end
end ReinasTercero
