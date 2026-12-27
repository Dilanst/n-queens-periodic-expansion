import ReinasRealiza

/-! Partición de un gas finito con incompatibilidades simétricas. -/
namespace ReinasUnion.Gas
open Finset
open scoped Classical
noncomputable section

variable {κ ι : Type}

/-- Cada subconjunto compatible contribuye una vez, incluido el vacío.
La relación sobre la diagonal no interviene. -/
def Z (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (S : Finset ι) (Y : Finset κ) : ℝ :=
  let libre : Finset ι → Prop := fun A => ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ D i j
  ∑ A ∈ S.powerset.filter libre, ∏ i ∈ A, W i Y

theorem vacio (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (Y : Finset κ) :
    Z D W ∅ Y = 1 := by
  simp [Z,Finset.filter_singleton]

theorem paso {D : ι → ι → Prop} (W : ι → Finset κ → ℝ) {S : Finset ι} {i : ι}
    (hd : Symmetric D) (hi : i ∉ S) (Y : Finset κ) :
    Z D W (insert i S) Y =
      Z D W S Y + W i Y * Z D W (S.filter fun j => ¬ D i j) Y := by
  let libre : Finset ι → Prop := fun A => ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ D i j
  let R := S.filter fun j => ¬ D i j
  have resto : (S.powerset.image (insert i)).filter libre =
      (R.powerset.filter libre).image (insert i) := by
    rw [filter_image]
    apply congrArg (Finset.image (insert i : Finset ι → Finset ι))
    ext A
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨hA,hl⟩
      constructor
      · intro j hj
        have hne : i ≠ j := fun e => hi (e.symm ▸ hA hj)
        exact mem_filter.mpr ⟨hA hj,hl _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) hne⟩
      · intro j hj k hk
        exact hl _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk)
    · rintro ⟨hA,hl⟩
      refine ⟨fun _ hj => (mem_filter.mp (hA hj)).1,?_⟩
      intro j hj k hk hne
      rcases mem_insert.mp hj with he | hjA
      · subst j
        rcases mem_insert.mp hk with he' | hkA
        · exact (hne he'.symm).elim
        · exact (mem_filter.mp (hA hkA)).2
      · rcases mem_insert.mp hk with he' | hkA
        · subst k
          exact fun h => (mem_filter.mp (hA hjA)).2 (hd h)
        · exact hl _ hjA _ hkA hne
  have separa : Disjoint (S.powerset.filter libre) ((R.powerset.filter libre).image (insert i)) := by
    apply disjoint_left.mpr
    intro A hA hB
    obtain ⟨B,_,rfl⟩ := mem_image.mp hB
    exact hi (mem_powerset.mp (mem_filter.mp hA).1 (mem_insert_self _ _))
  have ausente (A) (hA : A ∈ R.powerset.filter libre) : i ∉ A := by
    intro h
    exact hi (mem_filter.mp (mem_powerset.mp (mem_filter.mp hA).1 h)).1
  have unica (A) (hA : A ∈ R.powerset.filter libre) (B) (hB : B ∈ R.powerset.filter libre)
      (he : insert i A = insert i B) : A = B := by
    simpa only [erase_insert (ausente A hA),erase_insert (ausente B hB)] using
      congrArg (fun C : Finset ι => C.erase i) he
  change (∑ A ∈ (insert i S).powerset.filter libre, ∏ j ∈ A, W j Y) =
    (∑ A ∈ S.powerset.filter libre, ∏ j ∈ A, W j Y) +
    W i Y * ∑ A ∈ R.powerset.filter libre, ∏ j ∈ A, W j Y
  rw [powerset_insert,filter_union,resto,sum_union separa,sum_image unica,mul_sum]
  congr 1
  exact sum_congr rfl fun A hA => prod_insert (ausente A hA)

end
end ReinasUnion.Gas

