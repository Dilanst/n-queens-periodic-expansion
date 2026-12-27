import ReinasEmpareja.Precios

/-! Vecinos en el soporte físico. Las dos familias axiales se cuentan
en el tablero residual y el grado oblicuo se cobra sólo en la máscara. -/
namespace ReinasEmpareja.Vecinos
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

abbrev Sitio (s : ℕ) := Fin s × Fin s

variable {s : ℕ} {A U : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop} {α b : ℝ}

def incompatible (D : Sitio s → Sitio s → Prop) (i j : Sitio s) :=
  i.1 = j.1 ∨ i.2 = j.2 ∨ D i j

def vecinos (D : Sitio s → Sitio s → Prop) (A U : Finset (Sitio s)) :=
  A.filter fun j => ∃ i ∈ U, incompatible D i j

theorem simetria (h : Symmetric D) : Symmetric (incompatible D) := by
  intro i j hij
  unfold incompatible at hij ⊢
  exact hij.imp Eq.symm (fun he => he.imp Eq.symm (fun hd => h hd))

theorem porUno (hα : α ≤ 1) (i : Sitio s)
    (hd : ((A.filter (D i)).card : ℝ) ≤ 2*α*s) :
    (A.filter (incompatible D i)).card ≤ 4*s := by
  let X := ({i.1} : Finset (Fin s)) ×ˢ (univ : Finset (Fin s))
  let Y := (univ : Finset (Fin s)) ×ˢ ({i.2} : Finset (Fin s))
  have hx : X.card = s := by simp [X]
  have hy : Y.card = s := by simp [Y]
  have hsub : A.filter (incompatible D i) ⊆ X ∪ Y ∪ A.filter (D i) := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    unfold incompatible at he
    rcases he with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton.mpr h.symm,mem_univ _⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_univ _,mem_singleton.mpr h.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
  have hb : (A.filter (D i)).card ≤ 2*s := by
    have hh := hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg s : (0:ℝ) ≤ s))
    rw [mul_one] at hh
    exact_mod_cast hh
  calc
    _ ≤ (X ∪ Y).card + (A.filter (D i)).card := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ X.card + Y.card + 2*s := Nat.add_le_add (card_union_le _ _) hb
    _ = _ := by rw [hx,hy]; omega

theorem tam (hα : α ≤ 1)
    (hd : ∀ i ∈ A, ((A.filter (D i)).card : ℝ) ≤ 2*α*s) (hu : U ⊆ A) :
    (vecinos D A U).card ≤ 4*s*U.card := by
  have hsub : vecinos D A U ⊆ U.biUnion (fun i => A.filter (incompatible D i)) := by
    intro j hj
    obtain ⟨hj,i,hi,he⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,he⟩⟩
  calc
    _ ≤ ∑ i ∈ U, (A.filter (incompatible D i)).card :=
      (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ U, 4*s := sum_le_sum fun i hi => porUno hα i (hd i (hu hi))
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- Al cargar cada familia a todos los sitios donde encuentra el
vecindario se puede sobrecontar, pues los pesos ya son no negativos. -/
theorem precio (hα : α ≤ 1)
    (hd : ∀ i ∈ A, ((A.filter (D i)).card : ℝ) ≤ 2*α*s) (hu : U ⊆ A)
    {Γ : Finset (Finset (Sitio s))} {w : Finset (Sitio s) → ℝ}
    (hb : 0 ≤ b) (hw : ∀ γ ∈ Γ, 0 ≤ w γ)
    (hp : ∀ j ∈ A, (∑ γ ∈ Γ with j ∈ γ, w γ) ≤ b) :
    (∑ γ ∈ Γ with ∃ j ∈ vecinos D A U, j ∈ γ, w γ) ≤ 4*(s:ℝ)*U.card*b := by
  let V := vecinos D A U
  calc
    _ ≤ ∑ γ ∈ Γ, ∑ j ∈ V, if j ∈ γ then w γ else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun γ hγ => ?_
      have h0 (j) (_ : j ∈ V) : 0 ≤ (if j ∈ γ then w γ else 0) := by
        split
        · exact hw γ hγ
        · exact le_rfl
      split
      · rename_i he
        obtain ⟨j,hj,hj'⟩ := he
        simpa only [if_pos hj'] using single_le_sum
          (f:=fun j => if j ∈ γ then w γ else 0) h0 hj
      · exact sum_nonneg h0
    _ ≤ ∑ _ ∈ V, b := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter]
      exact hp j (mem_filter.mp hj).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hb
      exact_mod_cast tam hα hd hu

end
end ReinasEmpareja.Vecinos
