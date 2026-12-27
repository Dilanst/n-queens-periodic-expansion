import ReinasEnlace.Tres

namespace ReinasRealiza.Rango
open ReinasCoste Finset
open scoped Classical
noncomputable section

variable {D : Diagrama}

/-- Dos familias comunes fijan las dos coordenadas. El coste procede de
un único grupo, independientemente de la elección de los puertos. -/
theorem rango (hq : D.q = 3)
    (hu : ∀ i j : Fin D.q, i ≠ j → ∃ F G : Fam, F ≠ G ∧ D.Unido F i j ∧ D.Unido G i j) :
    D.rango = 4 := by
  have he (i j : Fin D.q) : D.Mismo i j := by
    by_cases h : i = j
    · subst j
      exact mismo_refl D i
    obtain ⟨F,G,hne,hF,hG⟩ := hu i j h
    exact rg_mismo_dos hne (rg_unido_mem hF) (rg_unido_mem hG)
  let a : Fin D.q := ⟨0,by omega⟩
  have hsub : D.grupos ⊆ {D.clase a} := by
    intro T hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact mem_singleton.mpr (clase_eq (he i a))
  have hp : D.p ≤ 1 := (card_le_card hsub).trans (card_singleton _).le
  have hl := rangoInterno D
  have hr := (ReinasTriple.Catalogo.rangoTres hq).1
  omega

theorem comunes (A B : Finset Fam) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) :
    ∃ F G : Fam, F ≠ G ∧ (F ∈ A ∧ F ∈ B) ∧ G ∈ A ∧ G ∈ B := by
  have h : (A ∪ B).card ≤ 4 :=
    (card_le_card (subset_univ _)).trans_eq (by decide : (univ : Finset Fam).card = 4)
  have he := card_union_add_card_inter A B
  by_contra hx
  have hh : (A ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro F hf G hg
    by_contra hn
    exact hx ⟨F,G,hn,mem_inter.mp hf,mem_inter.mp hg⟩
  omega

theorem saturado (hq : D.q = 3) (hs : ∀ i : Fin D.q, 3 ≤ (D.dirs i).card)
    (hu : ∀ (i j : Fin D.q), i ≠ j → ∀ F, F ∈ D.dirs i → F ∈ D.dirs j → D.Unido F i j) :
    D.rango = 4 := by
  apply rango hq
  intro i j hij
  obtain ⟨F,G,hn,⟨ha,hb⟩,hc,hd⟩ := comunes _ _ (hs i) (hs j)
  exact ⟨F,G,hn,hu i j hij F ha hb,hu i j hij G hc hd⟩

end
end ReinasRealiza.Rango
