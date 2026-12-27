import ReinasMascara.GeometriaMeta
namespace ReinasMascara
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
open ReinasEnergia
variable {n : ℕ}

theorem cardCuatro : LeyCuatro := by
  intro n i j
  have h₁ : i.val ∉ ({n+j.val, 2*n + (idD i j).val, 4*n + (idA i j).val} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have h₂ : n+j.val ∉ ({2*n + (idD i j).val, 4*n + (idA i j).val} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  have h₃ : 2*n + (idD i j).val ∉ ({4*n + (idA i j).val} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  rw [cuatro,card_insert_of_not_mem h₁,card_insert_of_not_mem h₂,
    card_insert_of_not_mem h₃,card_singleton]

/-- Los cuatro intervalos disjuntos impiden identificar líneas de familias distintas. -/
theorem tipoComun {i j k l : Fin n} {b : ℕ} (h : b ∈ cuatro i j ∩ cuatro k l) :
    (b = i.val ∧ i.val = k.val) ∨ (b = n+j.val ∧ j.val = l.val) ∨
    (b = 2*n + (idD i j).val ∧ (idD i j).val = (idD k l).val) ∨
    (b = 4*n + (idA i j).val ∧ (idA i j).val = (idA k l).val) := by
  simp only [cuatro,mem_inter,mem_insert,mem_singleton] at h
  rcases h with ⟨h₁|h₁|h₁|h₁,h₂|h₂|h₂|h₂⟩ <;> omega

theorem encuentro : LeyEncuentro := by
  intro n i j k l h
  have he : i.val ≠ k.val ∨ j.val ≠ l.val := by
    by_contra! hh
    exact h (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
  apply card_le_one.mpr
  intro b hb c hc
  have h₁ := tipoComun hb
  have h₂ := tipoComun hc
  simp only [idD,idA] at h₁ h₂
  rcases h₁ with ⟨hb',q⟩|⟨hb',q⟩|⟨hb',q⟩|⟨hb',q⟩ <;>
    rcases h₂ with ⟨hc',w⟩|⟨hc',w⟩|⟨hc',w⟩|⟨hc',w⟩ <;> omega

theorem choquesMascara : LeyChoques := by
  intro r s n a L hi hu hd t u htu
  rcases hu t with ht|⟨i,j,ht⟩
  · exact (card_le_card (inter_subset_left : a t ∩ a u ⊆ a t)).trans ht
  rcases hu u with hu'|⟨k,l,hu'⟩
  · exact (card_le_card (inter_subset_right : a t ∩ a u ⊆ a u)).trans hu'
  have hne : (i,j) ≠ (k,l) := by
    intro he
    have he' := Prod.mk.inj he
    rw [←he'.1,←he'.2] at hu'
    exact htu (hd t u i j ht hu')
  have hc : ((a t ∩ a u).image L).card = (a t ∩ a u).card :=
    card_image_of_injective _ hi
  rw [←hc,image_inter _ _ hi,ht,hu']
  exact encuentro i j k l hne

end
end ReinasMascara
