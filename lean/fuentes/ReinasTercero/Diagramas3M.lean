import ReinasTercero.Diagramas3L

/-! # Los diagramas como armazones, 13: dos enlaces entre dos raíces de una línea

Con dos raíces en una línea y dos enlaces hay dos sitios de tres puertos, sin nudos ni marca. Los dos puertos de
la línea común van unidos por una identidad y los otros cuatro, por el campo. O cada enlace queda en su sitio, o
el diagrama es uno de `cruzado`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} {F : Fam} {ρ : Fin D.q → ℕ}

/-- Los datos de un diagrama con dos enlaces y dos raíces en la línea F. -/
structure di_Doble (D : Diagrama) (F : Fam) : Prop where
  q : D.q = 2
  m : D.m = 0
  marca : D.marca = none
  tres : ∀ i < 2, (D.dirs i).card = 3
  k : D.k = 2
  propia : ∀ G i i', D.Unido G i i' → i ≠ i' → G = F

theorem di_dobleDe (h : di_DeForma D (.linea F) ρ) (hk : D.k = 2) (hq : D.q = 2) (hm : D.m = 0)
    (hn : D.marca = none) (h3 : ∀ i < 2, (D.dirs i).card = 3) : di_Doble D F where
  q := hq
  m := hm
  marca := hn
  tres := h3
  k := hk
  propia := fun G i i' hu hne => by
    let a : Fin D.q := ⟨i,hu.1⟩
    let b : Fin D.q := ⟨i',hu.2.1⟩
    have hab : ρ a ≠ ρ b := by
      intro e
      obtain ⟨r0,h0⟩ := h.todas 0 (by simp [Forma.raices])
      obtain ⟨r1,h1⟩ := h.todas 1 (by simp [Forma.raices])
      have hr : r0 ≠ r1 := fun e => by rw [e,h1] at h0; cases h0
      have v0 := r0.isLt
      have v1 := r1.isLt
      have hr' : (r0:ℕ) ≠ r1 := fun e => hr (Fin.ext e)
      have ha := a.isLt
      have hb := b.isLt
      have hne' : (a:ℕ) ≠ b := hne
      have e0 : a = r0 ∧ b = r1 ∨ a = r1 ∧ b = r0 := by
        rcases (show ((a:ℕ) = r0 ∧ (b:ℕ) = r1) ∨ ((a:ℕ) = r1 ∧ (b:ℕ) = r0) by omega) with ⟨x,y⟩ | ⟨x,y⟩
        · exact Or.inl ⟨Fin.ext x,Fin.ext y⟩
        · exact Or.inr ⟨Fin.ext x,Fin.ext y⟩
      rcases e0 with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y,h0,h1] at e <;> cases e
    have hc := (h.cumple _).mpr ⟨di_e 2,fun _ => rfl⟩ G a b hu
    have ma := h.menor a
    have mb := h.menor b
    simp only [Forma.raices] at ma mb
    generalize ρ a = x at hab hc ma
    generalize ρ b = y at hab hc mb
    revert hc hab
    interval_cases x <;> interval_cases y <;> cases F <;> cases G <;> decide

section Doble
variable (hv : D.Valido) (d : di_Doble D F)
include hv d

theorem di_puertosDoble {p : Puerto} : p ∈ D.Puertos ↔ ∃ i < 2, ∃ G ∈ D.dirs i, p = .sitio i G := by
  constructor
  · intro hp
    cases p with
    | sitio i G =>
      obtain ⟨a,b⟩ := (sitio_mem D i G).mp hp
      exact ⟨i,by rw [← d.q]; exact a,G,b,rfl⟩
    | nudo κ t => have := ((nudo_mem D κ t).mp hp).1; rw [d.m] at this; exact absurd this (Nat.not_lt_zero _)
    | marca => have := (marca_mem D).mp hp; rw [d.marca] at this; cases this
  · rintro ⟨i,hi,G,hG,rfl⟩
    exact (sitio_mem D i G).mpr ⟨by rw [d.q]; exact hi,hG⟩

/-- Un puerto en una identidad es el de la línea común, y va unido al del otro sitio. -/
theorem di_identidadDoble {i : ℕ} (hi : i < 2) {G : Fam} (hG : G ∈ D.dirs i)
    (ht : D.tipo (.sitio i G) = .identidad) : G = F ∧ D.par (.sitio i G) = .sitio (1-i) G := by
  have hp : Puerto.sitio i G ∈ D.Puertos := (sitio_mem D i G).mpr ⟨by rw [d.q]; exact hi,hG⟩
  rcases cb_parSitio hv hp ht with ⟨i',hne,e,hu⟩ | ⟨κ,t,e,-⟩ | e
  · have hi' : i' < 2 := by rw [← d.q]; exact hu.2.1
    have : i' = 1-i := by omega
    exact ⟨d.propia G i i' hu (Ne.symm hne),by rw [e,this]⟩
  · have := e ▸ (v_par hv hp).1
    have := ((nudo_mem D κ t).mp this).1
    rw [d.m] at this
    exact absurd this (Nat.not_lt_zero _)
  · have := e ▸ (v_par hv hp).1
    have := (marca_mem D).mp this
    rw [d.marca] at this
    cases this

/-- Los puertos de la línea común están, y unidos entre sí. -/
theorem di_comunDoble {i : ℕ} (hi : i < 2) : F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .identidad ∧
    D.par (.sitio i F) = .sitio (1-i) F := by
  have hex : ∃ p ∈ D.Puertos, D.tipo p = .identidad := by
    by_contra hno
    push_neg at hno
    have hc : D.Puertos ⊆ cb_C D := fun p hp => mem_filter.mpr ⟨hp,by
      cases e : D.tipo p with
      | identidad => exact absurd e (hno p hp)
      | campo => rfl⟩
    have h1 := (card_le_card hc).trans (cb_card_C hv)
    have h2 : D.Puertos.card = 6 := by
      have e : D.Puertos = (D.dirs 0).image (Puerto.sitio 0) ∪ (D.dirs 1).image (Puerto.sitio 1) := by
        ext p
        rw [di_puertosDoble hv d,mem_union,mem_image,mem_image]
        constructor
        · rintro ⟨i,hi,G,hG,rfl⟩
          interval_cases i
          · exact Or.inl ⟨G,hG,rfl⟩
          · exact Or.inr ⟨G,hG,rfl⟩
        · rintro (⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩)
          · exact ⟨0,by decide,G,hG,rfl⟩
          · exact ⟨1,by decide,G,hG,rfl⟩
      rw [e,card_union_of_disjoint,card_image_of_injective _ fun a b h => (Puerto.sitio.inj h).2,
        card_image_of_injective _ fun a b h => (Puerto.sitio.inj h).2,d.tres 0 (by decide),d.tres 1 (by decide)]
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨G,-,rfl⟩ := mem_image.mp hp
      obtain ⟨G',-,h⟩ := mem_image.mp hp'
      exact absurd (Puerto.sitio.inj h).1 (by decide)
    rw [h2,d.k] at h1
    omega
  obtain ⟨p,hp,ht⟩ := hex
  obtain ⟨j,hj,G,hG,rfl⟩ := (di_puertosDoble hv d).mp hp
  obtain ⟨rfl,e⟩ := di_identidadDoble hv d hj hG ht
  obtain ⟨h1,h2,-,h4⟩ := v_par hv hp
  rw [e] at h1 h2 h4
  by_cases hij : i = j
  · subst hij; exact ⟨hG,ht,e⟩
  · have : i = 1-j := by omega
    subst this
    refine ⟨((sitio_mem D _ _).mp h1).2,h4.trans ht,?_⟩
    rw [h2]
    congr 1
    omega

theorem di_campoDoble {i : ℕ} (hi : i < 2) {G : Fam} (hG : G ∈ D.dirs i) (hF : G ≠ F) :
    D.tipo (.sitio i G) = .campo := by
  cases e : D.tipo (.sitio i G) with
  | identidad => exact absurd (di_identidadDoble hv d hi hG e).1 hF
  | campo => rfl

/-- El compañero de un puerto del campo es otro puerto del campo. -/
theorem di_otroDoble {i : ℕ} (hi : i < 2) {G : Fam} (hG : G ∈ D.dirs i) (hF : G ≠ F) :
    ∃ j < 2, ∃ H ∈ D.dirs j, H ≠ F ∧ D.par (.sitio i G) = .sitio j H := by
  have hp : Puerto.sitio i G ∈ D.Puertos := (sitio_mem D i G).mpr ⟨by rw [d.q]; exact hi,hG⟩
  obtain ⟨h1,h2,-,h4⟩ := v_par hv hp
  obtain ⟨j,hj,H,hH,e⟩ := (di_puertosDoble hv d).mp h1
  refine ⟨j,hj,H,hH,fun h => ?_,e⟩
  rw [e,di_campoDoble hv d hi hG hF,h,(di_comunDoble hv d hj).2.1] at h4
  cases h4

/-- Si las dos parejas de puertos del campo van de un sitio al otro, el diagrama es `cruzado`. -/
theorem di_esCruzado {X Y X' Y' : Fam} (hb : Bueno F X Y X' Y') (e0 : D.dirs 0 = {F,X,X'})
    (e1 : D.dirs 1 = {F,Y,Y'}) (p1 : D.par (.sitio 0 X) = .sitio 1 Y) (p2 : D.par (.sitio 0 X') = .sitio 1 Y') :
    D = cruzado F X Y X' Y' := by
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hb
  have m0 (G : Fam) : G ∈ D.dirs 0 ↔ G = F ∨ G = X ∨ G = X' := by rw [e0]; simp
  have m1 (G : Fam) : G ∈ D.dirs 1 ↔ G = F ∨ G = Y ∨ G = Y' := by rw [e1]; simp
  have en {i : ℕ} (hi : i < 2) {G : Fam} (hG : G ∈ D.dirs i) : Puerto.sitio i G ∈ D.Puertos :=
    (sitio_mem D i G).mpr ⟨by rw [d.q]; exact hi,hG⟩
  have q1 : D.par (.sitio 1 Y) = .sitio 0 X := by
    rw [← p1]; exact (v_par hv (en (by decide) ((m0 X).mpr (Or.inr (Or.inl rfl))))).2.1
  have q2 : D.par (.sitio 1 Y') = .sitio 0 X' := by
    rw [← p2]; exact (v_par hv (en (by decide) ((m0 X').mpr (Or.inr (Or.inr rfl))))).2.1
  have c0 := di_comunDoble hv d (i := 0) (by decide)
  have c1 := di_comunDoble hv d (i := 1) (by decide)
  have fuera {p : Puerto} (hp : p ∉ D.Puertos) := v_fuera hv hp
  have todo (p : Puerto) : D.par p = (cruzado F X Y X' Y').par p ∧ D.tipo p = (cruzado F X Y X' Y').tipo p := by
    cases p with
    | nudo κ t =>
      exact fuera fun hp => by have := ((nudo_mem D κ t).mp hp).1; rw [d.m] at this; omega
    | marca => exact fuera fun hp => by have := (marca_mem D).mp hp; rw [d.marca] at this; cases this
    | sitio i G =>
      match i with
      | 0 =>
        rw [cPar0,cTipo0]
        by_cases g1 : G = F
        · subst g1
          rw [if_pos rfl,if_neg (by simp [n1,n2])]
          exact ⟨c0.2.2,c0.2.1⟩
        by_cases g2 : G = X
        · subst g2
          rw [if_neg g1,if_pos rfl,if_pos (Or.inl rfl)]
          exact ⟨p1,di_campoDoble hv d (by decide) ((m0 G).mpr (Or.inr (Or.inl rfl))) g1⟩
        by_cases g3 : G = X'
        · subst g3
          rw [if_neg g1,if_neg g2,if_pos rfl,if_pos (Or.inr rfl)]
          exact ⟨p2,di_campoDoble hv d (by decide) ((m0 G).mpr (Or.inr (Or.inr rfl))) g1⟩
        rw [if_neg g1,if_neg g2,if_neg g3,if_neg (by simp [g2,g3])]
        exact fuera fun hp => by
          rcases (m0 G).mp ((sitio_mem D 0 G).mp hp).2 with r | r | r
          · exact g1 r
          · exact g2 r
          · exact g3 r
      | 1 =>
        rw [cPar1,cTipo1]
        by_cases g1 : G = F
        · subst g1
          rw [if_pos rfl,if_neg (by simp [n4,n5])]
          exact ⟨c1.2.2,c1.2.1⟩
        by_cases g2 : G = Y
        · subst g2
          rw [if_neg g1,if_pos rfl,if_pos (Or.inl rfl)]
          exact ⟨q1,di_campoDoble hv d (by decide) ((m1 G).mpr (Or.inr (Or.inl rfl))) g1⟩
        by_cases g3 : G = Y'
        · subst g3
          rw [if_neg g1,if_neg g2,if_pos rfl,if_pos (Or.inr rfl)]
          exact ⟨q2,di_campoDoble hv d (by decide) ((m1 G).mpr (Or.inr (Or.inr rfl))) g1⟩
        rw [if_neg g1,if_neg g2,if_neg g3,if_neg (by simp [g2,g3])]
        exact fuera fun hp => by
          rcases (m1 G).mp ((sitio_mem D 1 G).mp hp).2 with r | r | r
          · exact g1 r
          · exact g2 r
          · exact g3 r
      | i+2 =>
        exact fuera fun hp => by have := ((sitio_mem D _ G).mp hp).1; rw [d.q] at this; omega
  refine Diagrama.ext d.q (funext fun i => ?_) d.m (funext fun κ => ?_) (funext fun κ => ?_) d.marca
    (funext fun p => (todo p).1) (funext fun p => (todo p).2)
  · change _ = if i = 0 then _ else if i = 1 then _ else ∅
    split_ifs with a b
    · rw [a,e0]
    · rw [b,e1]
    · exact v_dirs hv (by rw [d.q]; omega)
  · exact (v_norm hv (by rw [d.m]; exact Nat.zero_le _)).2
  · exact (v_norm hv (by rw [d.m]; exact Nat.zero_le _)).1

/-- O cada enlace queda en su sitio, o el diagrama es uno de `cruzado`. -/
theorem di_dosCasos : (∀ i < 2, ∀ G ∈ D.dirs i, G ≠ F → ∃ H, D.par (.sitio i G) = .sitio i H) ∨
    ∃ X Y X' Y', Bueno F X Y X' Y' ∧ D = cruzado F X Y X' Y' := by
  have dos {i : ℕ} (hi : i < 2) : ∃ X X', X ≠ X' ∧ F ≠ X ∧ F ≠ X' ∧ D.dirs i = {F,X,X'} := by
    have hF := (di_comunDoble hv d hi).1
    obtain ⟨X,X',hn,e⟩ := card_eq_two.mp (show ((D.dirs i).erase F).card = 2 by
      rw [card_erase_of_mem hF,d.tres i hi])
    have h1 : X ∈ (D.dirs i).erase F := by rw [e]; simp
    have h2 : X' ∈ (D.dirs i).erase F := by rw [e]; simp
    exact ⟨X,X',hn,(ne_of_mem_erase h1).symm,(ne_of_mem_erase h2).symm,by rw [← insert_erase hF,e]⟩
  obtain ⟨X,X',x1,x2,x3,e0⟩ := dos (i := 0) (by decide)
  obtain ⟨Z,Z',z1,z2,z3,e1⟩ := dos (i := 1) (by decide)
  have m0 (G : Fam) : G ∈ D.dirs 0 ↔ G = F ∨ G = X ∨ G = X' := by rw [e0]; simp
  have m1 (G : Fam) : G ∈ D.dirs 1 ↔ G = F ∨ G = Z ∨ G = Z' := by rw [e1]; simp
  have en {i : ℕ} (hi : i < 2) {G : Fam} (hG : G ∈ D.dirs i) : Puerto.sitio i G ∈ D.Puertos :=
    (sitio_mem D i G).mpr ⟨by rw [d.q]; exact hi,hG⟩
  have hX : X ∈ D.dirs 0 := (m0 X).mpr (Or.inr (Or.inl rfl))
  have hX' : X' ∈ D.dirs 0 := (m0 X').mpr (Or.inr (Or.inr rfl))
  have vX := v_par hv (en (by decide) hX)
  have vX' := v_par hv (en (by decide) hX')
  obtain ⟨j,hj,H,hH,hHF,e⟩ := di_otroDoble hv d (by decide) hX x2.symm
  obtain ⟨j',hj',H',hH',hHF',e'⟩ := di_otroDoble hv d (by decide) hX' x3.symm
  -- las dos parejas cruzadas, con la otra familia del segundo sitio
  have fin (W W' : Fam) (w1 : W ≠ W') (w2 : F ≠ W) (w3 : F ≠ W') (ew : D.dirs 1 = {F,W,W'})
      (eW : D.par (.sitio 0 X) = .sitio 1 W) : ∃ X Y X' Y', Bueno F X Y X' Y' ∧ D = cruzado F X Y X' Y' := by
    have hb : Bueno F X W X' W' := ⟨x2,x3,x1,w2,w3,w1⟩
    refine ⟨X,W,X',W',hb,di_esCruzado hv d hb e0 ew eW ?_⟩
    interval_cases j'
    · exfalso
      rcases (m0 H').mp hH' with r | r | r
      · exact hHF' r
      · rw [e',r] at vX'
        rw [eW] at vX'
        exact absurd vX'.2.1 (by simp)
      · rw [e',r] at vX'
        exact vX'.2.2.1 rfl
    · have : H' = W' := by
        rw [ew] at hH'
        simp only [mem_insert,mem_singleton] at hH'
        rcases hH' with r | r | r
        · exact absurd r hHF'
        · exfalso
          rw [e',r,← eW] at vX'
          rw [vX.2.1] at vX'
          exact x1 (Puerto.sitio.inj vX'.2.1).2
        · exact r
      rw [e',this]
  interval_cases j
  · left
    have hHX : H = X' := by
      rcases (m0 H).mp hH with r | r | r
      · exact absurd r hHF
      · rw [e,r] at vX
        exact absurd rfl vX.2.2.1
      · exact r
    subst hHX
    have eX' : D.par (.sitio 0 H) = .sitio 0 X := by rw [← e]; exact vX.2.1
    intro i hi G hG hGF
    interval_cases i
    · rcases (m0 G).mp hG with r | r | r
      · exact absurd r hGF
      · exact ⟨H,by rw [r]; exact e⟩
      · exact ⟨X,by rw [r]; exact eX'⟩
    · obtain ⟨l,hl,J,hJ,hJF,e2⟩ := di_otroDoble hv d (by decide) hG hGF
      interval_cases l
      · exfalso
        have v := (v_par hv (en (by decide) hG)).2.1
        rw [e2] at v
        rcases (m0 J).mp hJ with r | r | r
        · exact hJF r
        · rw [r,e] at v
          exact absurd (Puerto.sitio.inj v).1 (by decide)
        · rw [r,eX'] at v
          exact absurd (Puerto.sitio.inj v).1 (by decide)
      · exact ⟨J,e2⟩
  · right
    rcases (m1 H).mp hH with r | r | r
    · exact absurd r hHF
    · subst r; exact fin H Z' z1 z2 z3 e1 e
    · subst r
      exact fin H Z z1.symm z3 z2 (by rw [e1]; congr 1; exact pair_comm _ _) e

end Doble

end
end ReinasTercero
