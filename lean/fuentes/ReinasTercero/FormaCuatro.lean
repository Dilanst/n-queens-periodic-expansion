import ReinasTercero.FormaDos

/-! # `LeyForma`, 5: cuatro grupos

Son cuatro sitios solos con tres direcciones con vecina, así que cada pareja está unida en una familia y las
tres de cada sitio son distintas. Se nombra a los otros tres por la familia que los une al primero: quedan
dieciséis repartos, cuatro por cada familia que le falta al primero. En doce los sitios coincidirían; los otros
cuatro son el cuadrado, visto desde un vértice de cada diagonal, y el rombo, igual. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama
noncomputable section

variable {D : Diagrama}

/-! ## Las dos figuras -/

/-- La familia que une dos vértices del rombo (`false`) o del cuadrado (`true`). -/
def fo_lado : Bool → Fin 4 → Fin 4 → Fam
  | false, 0, 1 => .A | false, 0, 2 => .C | false, 0, 3 => .D
  | false, 1, 2 => .D | false, 1, 3 => .R | false, 2, 3 => .A
  | true, 0, 1 => .R | true, 0, 2 => .C | true, 0, 3 => .D
  | true, 1, 2 => .A | true, 1, 3 => .C | true, 2, 3 => .R
  | _, _, _ => .R

theorem fo_ladoBien (t : Bool) (a b : Fin 4) (h : a < b) (x : Fin 4 → ℤ) :
    idx (fo_lado t a b) ((Forma.cuatro t).casilla a x).1 ((Forma.cuatro t).casilla a x).2 =
      idx (fo_lado t a b) ((Forma.cuatro t).casilla b x).1 ((Forma.cuatro t).casilla b x).2 := by
  cases t <;> fin_cases a <;> fin_cases b <;> first
    | exact absurd h (by decide)
    | (simp [fo_lado,idx,Forma.casilla]; done)
    | (simp [fo_lado,idx,Forma.casilla]; ring)

/-- Cuatro sitios solos unidos como los vértices de una figura están en ella, con todo paso entero. -/
theorem fo_figura (hsolo : ∀ i j : Fin D.q, D.Mismo i j → i = j) (hq : D.q = 4) (t : Bool)
    (v : Fin 4 → Fin D.q) (hne : ∀ a b, a < b → v a ≠ v b)
    (hE : ∀ a b, a < b → fo_E D (fo_lado t a b) (v a) (v b)) :
    ∃ ρ : Fin D.q → ℕ, (∀ i, ρ i < 4) ∧ (∀ k < 4, ∃ i, ρ i = k) ∧
      ∀ pos, Cumple D pos ↔ ∃ x, ∀ i, pos i = (Forma.cuatro t).casilla (ρ i) x := by
  have hi : Function.Injective v := by
    intro a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (hne a b hab)
    · exact hab
    · exact absurd h.symm (hne b a hab)
  have hs : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hi,by simp [hq]⟩).2
  let w : Fin D.q → Fin 4 := Function.surjInv hs
  have hw (a : Fin 4) : w (v a) = a := hi (Function.surjInv_eq hs (v a))
  refine ⟨fun i => (w i).val,fun i => (w i).isLt,fun k hk => ⟨v ⟨k,hk⟩,by simp only [hw]⟩,
    fun pos => ⟨fun h => ?_,?_⟩⟩
  · have e (a b : Fin 4) (hab : a < b) := fo_cumple.mp h _ _ _ (hE a b hab)
    refine ⟨![(pos (v 0)).1,(pos (v 0)).2,(pos (v 3)).1-(pos (v 0)).1,0],fun i => ?_⟩
    obtain ⟨a,rfl⟩ := hs i
    simp only [hw]
    have e1 := e 0 1 (by decide)
    have e2 := e 0 2 (by decide)
    have e3 := e 0 3 (by decide)
    have e4 := e 1 2 (by decide)
    have e5 := e 1 3 (by decide)
    have e6 := e 2 3 (by decide)
    cases t <;> simp only [fo_lado,idx] at e1 e2 e3 e4 e5 e6 <;> fin_cases a <;>
      refine Prod.ext ?_ ?_ <;> simp [Forma.casilla] <;> omega
  · rintro ⟨x,hx⟩
    rw [fo_cumple]
    intro F i j hF
    obtain ⟨a,rfl⟩ := hs i
    obtain ⟨b,rfl⟩ := hs j
    rw [hx,hx]
    simp only [hw]
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [fo_E_unica (fun h => hne a b hab (hsolo _ _ h)) hF (hE a b hab)]
      exact fo_ladoBien t a b hab x
    · rw [hab]
    · rw [fo_E_unica (fun h => hne b a hab (hsolo _ _ h)) (fo_E_vuelta hF) (hE b a hab)]
      exact (fo_ladoBien t b a hab x).symm

/-! ## Cuatro sitios solos -/

/-- Cada pareja de sitios tiene un enlace, las familias de cada sitio son distintas y le falta una. -/
structure fo_Red (D : Diagrama) : Prop where
  solo : ∀ i j : Fin D.q, D.Mismo i j → i = j
  hay : ∀ i j : Fin D.q, i ≠ j → ∃ F, fo_E D F i j
  dist : ∀ (F : Fam) (i j l : Fin D.q), i ≠ j → i ≠ l → fo_E D F i j → fo_E D F i l → j = l
  falta : ∀ i : Fin D.q, ∃ X : Fam, ∀ F, F ≠ X → ∃ j, i ≠ j ∧ fo_E D F i j

theorem fo_red (hq : D.q = 4) (h : ∀ g ∈ D.grupos, g.card = 1 ∧ D.b g = 3) : fo_Red D := by
  classical
  have hsolo (i j : Fin D.q) (hm : D.Mismo i j) : i = j :=
    card_le_one.mp (le_of_eq (h _ (mem_image_of_mem _ (mem_univ i))).1) _
      ((mem_clase D i i).mpr (mismo_refl D i)) _ ((mem_clase D i j).mpr hm)
  have hH (i : Fin D.q) : (rg_H D i).card = 3 := by
    rw [← rg_b]; exact (h _ (mem_image_of_mem _ (mem_univ i))).2
  have hvec (i j : Fin D.q) (hij : i ≠ j) : ∃ F ∈ rg_H D i, rg_vec D i F = j := by
    have hsub : (rg_H D i).image (rg_vec D i) ⊆ univ.erase i := by
      intro a ha
      obtain ⟨F,hF,rfl⟩ := mem_image.mp ha
      exact mem_erase.mpr ⟨rg_vec_ne (rg_mem_H.mp hF),mem_univ _⟩
    have hcard : ((rg_H D i).image (rg_vec D i)).card = 3 := by
      rw [card_image_of_injOn fun F hF F' hF' e => rg_vec_iny (rg_mem_H.mp hF) (rg_mem_H.mp hF') e,hH]
    have e := eq_of_subset_of_card_le hsub (by
      rw [hcard,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,hq])
    exact mem_image.mp (e ▸ mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  have hfam (F : Fam) (i j : Fin D.q) (hij : i ≠ j) (hE : fo_E D F i j) : rg_vec D i F = j := by
    obtain ⟨F',hF',rfl⟩ := hvec i j hij
    rw [fo_E_unica (fun hm => hij (hsolo _ _ hm)) hE (rg_vec_ecu (rg_mem_H.mp hF'))]
  refine ⟨hsolo,fun i j hij => ?_,fun F i j l hij hil hj hl => ?_,fun i => ?_⟩
  · obtain ⟨F,hF,rfl⟩ := hvec i j hij
    exact ⟨F,rg_vec_ecu (rg_mem_H.mp hF)⟩
  · rw [← hfam F i j hij hj,hfam F i l hil hl]
  · have h1 : (univ \ rg_H D i).card = 1 := by
      rw [card_sdiff (subset_univ _),hH]; rfl
    obtain ⟨X,hX⟩ := card_eq_one.mp h1
    refine ⟨X,fun F hF => ?_⟩
    have hm : F ∈ rg_H D i := by
      by_contra hn
      have : F ∈ univ \ rg_H D i := mem_sdiff.mpr ⟨mem_univ _,hn⟩
      rw [hX,mem_singleton] at this
      exact hF this
    exact ⟨_,(rg_vec_ne (rg_mem_H.mp hm)).symm,rg_vec_ecu (rg_mem_H.mp hm)⟩

variable {s0 s1 s2 s3 : Fin D.q} {F1 F2 F3 : Fam}

/-- Vistos desde el primer sitio, los otros tres son distintos, y sus familias, distintas en cada uno. -/
theorem fo_resto (h : fo_Red D) (h1 : s0 ≠ s1) (h2 : s0 ≠ s2) (h3 : s0 ≠ s3) (e1 : fo_E D F1 s0 s1)
    (e2 : fo_E D F2 s0 s2) (e3 : fo_E D F3 s0 s3) (n12 : F1 ≠ F2) (n13 : F1 ≠ F3) (n23 : F2 ≠ F3) :
    (s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3) ∧ ∃ G1 G2 G3 : Fam, fo_E D G1 s1 s2 ∧ fo_E D G2 s1 s3 ∧ fo_E D G3 s2 s3 ∧
      (G1 ≠ F1 ∧ G1 ≠ F2) ∧ (G2 ≠ F1 ∧ G2 ≠ F3) ∧ (G3 ≠ F2 ∧ G3 ≠ F3) ∧ G1 ≠ G2 ∧ G1 ≠ G3 ∧ G2 ≠ G3 := by
  have m12 : s1 ≠ s2 := by
    rintro rfl; exact n12 (fo_E_unica (fun hm => h1 (h.solo _ _ hm)) e1 e2)
  have m13 : s1 ≠ s3 := by
    rintro rfl; exact n13 (fo_E_unica (fun hm => h1 (h.solo _ _ hm)) e1 e3)
  have m23 : s2 ≠ s3 := by
    rintro rfl; exact n23 (fo_E_unica (fun hm => h2 (h.solo _ _ hm)) e2 e3)
  obtain ⟨G1,g1⟩ := h.hay _ _ m12
  obtain ⟨G2,g2⟩ := h.hay _ _ m13
  obtain ⟨G3,g3⟩ := h.hay _ _ m23
  refine ⟨⟨m12,m13,m23⟩,G1,G2,G3,g1,g2,g3,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩ <;> rintro rfl
  · exact h2 (h.dist _ s1 s0 s2 h1.symm m12 (fo_E_vuelta e1) g1)
  · exact h1 (h.dist _ s2 s0 s1 h2.symm m12.symm (fo_E_vuelta e2) (fo_E_vuelta g1))
  · exact h3 (h.dist _ s1 s0 s3 h1.symm m13 (fo_E_vuelta e1) g2)
  · exact h1 (h.dist _ s3 s0 s1 h3.symm m13.symm (fo_E_vuelta e3) (fo_E_vuelta g2))
  · exact h3 (h.dist _ s2 s0 s3 h2.symm m23 (fo_E_vuelta e2) g3)
  · exact h2 (h.dist _ s3 s0 s2 h3.symm m23.symm (fo_E_vuelta e3) (fo_E_vuelta g3))
  · exact m23 (h.dist _ s1 s2 s3 m12 m13 g1 g2)
  · exact m13 (h.dist _ s2 s1 s3 m12.symm m23 (fo_E_vuelta g1) g3)
  · exact m12 (h.dist _ s3 s1 s2 m13.symm m23.symm (fo_E_vuelta g2) (fo_E_vuelta g3))

theorem fo_idxR (r c : ℝ) : fo_idx .R r c = r := by simp [fo_idx,cf]
theorem fo_idxC (r c : ℝ) : fo_idx .C r c = c := by simp [fo_idx,cf]
theorem fo_idxD (r c : ℝ) : fo_idx .D r c = r - c := by simp [fo_idx,cf,sub_eq_add_neg]
theorem fo_idxA (r c : ℝ) : fo_idx .A r c = r + c := by simp [fo_idx,cf]

/-- Si los seis enlaces no dejan más solución real que la de los sitios juntos, el reparto no sale. -/
theorem fo_malo (h : fo_Red D) (h1 : s0 ≠ s1) {G1 G2 G3 : Fam} (e1 : fo_E D F1 s0 s1) (e2 : fo_E D F2 s0 s2)
    (e3 : fo_E D F3 s0 s3) (g1 : fo_E D G1 s1 s2) (g2 : fo_E D G2 s1 s3) (g3 : fo_E D G3 s2 s3)
    (H : ∀ r0 r1 r2 r3 c0 c1 c2 c3 : ℝ, fo_idx F1 r0 c0 = fo_idx F1 r1 c1 →
      fo_idx F2 r0 c0 = fo_idx F2 r2 c2 → fo_idx F3 r0 c0 = fo_idx F3 r3 c3 →
      fo_idx G1 r1 c1 = fo_idx G1 r2 c2 → fo_idx G2 r1 c1 = fo_idx G2 r3 c3 →
      fo_idx G3 r2 c2 = fo_idx G3 r3 c3 → r0 = r1 ∧ c0 = c1) : False :=
  h1 (h.solo _ _ (fo_mismoDe fun _ _ hy => H _ _ _ _ _ _ _ _ (hy _ _ _ e1) (hy _ _ _ e2) (hy _ _ _ e3)
    (hy _ _ _ g1) (hy _ _ _ g2) (hy _ _ _ g3)))

/-- Los cuatro repartos que quedan con cada familia que falta en el primer sitio: el primero de cada lista es
el bueno. -/
theorem fo_repartos (G1 G2 G3 : Fam) (n1 : G1 ≠ F1 ∧ G1 ≠ F2) (n2 : G2 ≠ F1 ∧ G2 ≠ F3) (n3 : G3 ≠ F2 ∧ G3 ≠ F3)
    (n12 : G1 ≠ G2) (n13 : G1 ≠ G3) (n23 : G2 ≠ G3) :
    ((F1,F2,F3) = (.R,.C,.D) → (G1,G2,G3) = (.A,.C,.R) ∨ (G1,G2,G3) = (.D,.C,.R) ∨ (G1,G2,G3) = (.D,.A,.R) ∨
      (G1,G2,G3) = (.D,.C,.A)) ∧
    ((F1,F2,F3) = (.R,.C,.A) → (G1,G2,G3) = (.D,.C,.R) ∨ (G1,G2,G3) = (.A,.C,.R) ∨ (G1,G2,G3) = (.A,.D,.R) ∨
      (G1,G2,G3) = (.A,.C,.D)) ∧
    ((F1,F2,F3) = (.C,.D,.A) → (G1,G2,G3) = (.A,.D,.R) ∨ (G1,G2,G3) = (.A,.D,.C) ∨ (G1,G2,G3) = (.R,.D,.C) ∨
      (G1,G2,G3) = (.A,.R,.C)) ∧
    ((F1,F2,F3) = (.R,.D,.A) → (G1,G2,G3) = (.A,.D,.C) ∨ (G1,G2,G3) = (.A,.D,.R) ∨ (G1,G2,G3) = (.C,.D,.R) ∨
      (G1,G2,G3) = (.A,.C,.R)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro ⟨⟩ <;> revert G1 G2 G3 <;> decide

/-! ## El cuadrado y el rombo -/

theorem fo_seis {P : Fin 4 → Fin 4 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3)
    (h23 : P 2 3) (a b : Fin 4) (h : a < b) : P a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | assumption

/-- Cuatro sitios solos con todas las parejas unidas están en un rombo o en un cuadrado. -/
theorem fo_vertices (h : fo_Red D) (hq : D.q = 4) : ∃ (t : Bool) (ρ : Fin D.q → ℕ), (∀ i, ρ i < 4) ∧
    (∀ k < 4, ∃ i, ρ i = k) ∧ ∀ pos, Cumple D pos ↔ ∃ x, ∀ i, pos i = (Forma.cuatro t).casilla (ρ i) x := by
  let s0 : Fin D.q := ⟨0,by omega⟩
  obtain ⟨X,hX⟩ := h.falta s0
  cases X
  · obtain ⟨s1,h1,e1⟩ := hX .C (by decide)
    obtain ⟨s2,h2,e2⟩ := hX .D (by decide)
    obtain ⟨s3,h3,e3⟩ := hX .A (by decide)
    obtain ⟨⟨m12,m13,m23⟩,G1,G2,G3,g1,g2,g3,n1,n2,n3,n4,n5,n6⟩ :=
      fo_resto h h1 h2 h3 e1 e2 e3 (by decide) (by decide) (by decide)
    rcases (fo_repartos G1 G2 G3 n1 n2 n3 n4 n5 n6).2.2.1 rfl with e | e | e | e <;> cases e
    · exact ⟨false,fo_figura h.solo hq false ![s0,s3,s1,s2]
        (fo_seis h3 h1 h2 m13.symm m23.symm m12)
        (fo_seis e3 e1 e2 (fo_E_vuelta g2) (fo_E_vuelta g3) g1)⟩
    all_goals
      refine (fo_malo h h1 e1 e2 e3 g1 g2 g3 ?_).elim
      intro r0 r1 r2 r3 c0 c1 c2 c3 k1 k2 k3 k4 k5 k6
      simp only [fo_idxR,fo_idxC,fo_idxD,fo_idxA] at k1 k2 k3 k4 k5 k6
      constructor <;> linarith
  · obtain ⟨s1,h1,e1⟩ := hX .R (by decide)
    obtain ⟨s2,h2,e2⟩ := hX .D (by decide)
    obtain ⟨s3,h3,e3⟩ := hX .A (by decide)
    obtain ⟨⟨m12,m13,m23⟩,G1,G2,G3,g1,g2,g3,n1,n2,n3,n4,n5,n6⟩ :=
      fo_resto h h1 h2 h3 e1 e2 e3 (by decide) (by decide) (by decide)
    rcases (fo_repartos G1 G2 G3 n1 n2 n3 n4 n5 n6).2.2.2 rfl with e | e | e | e <;> cases e
    · exact ⟨false,fo_figura h.solo hq false ![s3,s0,s2,s1]
        (fo_seis h3.symm m23.symm m13.symm h2 h1 m12.symm)
        (fo_seis (fo_E_vuelta e3) (fo_E_vuelta g3) (fo_E_vuelta g2) e2 e1 (fo_E_vuelta g1))⟩
    all_goals
      refine (fo_malo h h1 e1 e2 e3 g1 g2 g3 ?_).elim
      intro r0 r1 r2 r3 c0 c1 c2 c3 k1 k2 k3 k4 k5 k6
      simp only [fo_idxR,fo_idxC,fo_idxD,fo_idxA] at k1 k2 k3 k4 k5 k6
      constructor <;> linarith
  · obtain ⟨s1,h1,e1⟩ := hX .R (by decide)
    obtain ⟨s2,h2,e2⟩ := hX .C (by decide)
    obtain ⟨s3,h3,e3⟩ := hX .A (by decide)
    obtain ⟨⟨m12,m13,m23⟩,G1,G2,G3,g1,g2,g3,n1,n2,n3,n4,n5,n6⟩ :=
      fo_resto h h1 h2 h3 e1 e2 e3 (by decide) (by decide) (by decide)
    rcases (fo_repartos G1 G2 G3 n1 n2 n3 n4 n5 n6).2.1 rfl with e | e | e | e <;> cases e
    · exact ⟨true,fo_figura h.solo hq true ![s1,s0,s3,s2]
        (fo_seis h1.symm m13 m12 h3 h2 m23.symm)
        (fo_seis (fo_E_vuelta e1) g2 g1 e3 e2 (fo_E_vuelta g3))⟩
    all_goals
      refine (fo_malo h h1 e1 e2 e3 g1 g2 g3 ?_).elim
      intro r0 r1 r2 r3 c0 c1 c2 c3 k1 k2 k3 k4 k5 k6
      simp only [fo_idxR,fo_idxC,fo_idxD,fo_idxA] at k1 k2 k3 k4 k5 k6
      constructor <;> linarith
  · obtain ⟨s1,h1,e1⟩ := hX .R (by decide)
    obtain ⟨s2,h2,e2⟩ := hX .C (by decide)
    obtain ⟨s3,h3,e3⟩ := hX .D (by decide)
    obtain ⟨⟨m12,m13,m23⟩,G1,G2,G3,g1,g2,g3,n1,n2,n3,n4,n5,n6⟩ :=
      fo_resto h h1 h2 h3 e1 e2 e3 (by decide) (by decide) (by decide)
    rcases (fo_repartos G1 G2 G3 n1 n2 n3 n4 n5 n6).1 rfl with e | e | e | e <;> cases e
    · exact ⟨true,fo_figura h.solo hq true ![s0,s1,s2,s3]
        (fo_seis h1 h2 h3 m12 m13 m23) (fo_seis e1 e2 e3 g1 g2 g3)⟩
    all_goals
      refine (fo_malo h h1 e1 e2 e3 g1 g2 g3 ?_).elim
      intro r0 r1 r2 r3 c0 c1 c2 c3 k1 k2 k3 k4 k5 k6
      simp only [fo_idxR,fo_idxC,fo_idxD,fo_idxA] at k1 k2 k3 k4 k5 k6
      constructor <;> linarith

theorem fo_formaCuatro (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 4) : fo_Concluye D := by
  obtain ⟨hf,hm,hk,hq,hg⟩ := fo_cuatro hv hc h1 hp
  obtain ⟨t,ρ,h1,h2,h3⟩ := fo_vertices (fo_red hq hg) hq
  exact ⟨.cuatro t,ρ,h1,h2,h3,fun _ => ⟨hf,hm⟩,fun h => absurd h (by simp),fun _ => hk,
    fun ⟨F,h⟩ => absurd h (by simp)⟩

end
end ReinasTercero
