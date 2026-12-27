import ReinasPaso.BorradoMeta

namespace ReinasPaso
open Finset
noncomputable section
open scoped Classical

/-- Al sumar las cuatro masas de línea, sólo e se cuenta varias veces.
Cada casilla retirada pierde al menos una de sus incidencias. -/
theorem quita : LeyQuita := by
  intro r s a p e hp hc he hi hl
  let U := univ.filter fun i => ¬ Disjoint (a i) (a e)
  have hm : (∑ i ∈ U, p i) = 4 - 3*p e := by
    rw [eq_sub_iff_add_eq]
    calc
      _ = ∑ i : Fin s, ((if ¬ Disjoint (a i) (a e) then p i else 0) +
          (if i = e then 3*p e else 0)) := by
        rw [sum_add_distrib,← sum_filter]
        simp [U]
      _ = ∑ i : Fin s, ∑ j ∈ a e, (if j ∈ a i then p i else 0) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]
        by_cases h : Disjoint (a i) (a e)
        · have h0 := Finset.disjoint_iff_inter_eq_empty.mp h
          have hne : i ≠ e := by
            intro h'
            subst i
            rw [inter_self] at h0
            simp [h0] at he
          simp [h,hne,h0]
        have hpos := card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
        rw [if_pos h]
        by_cases h' : i = e
        · subst i
          rw [if_pos rfl,inter_self,he]
          push_cast
          ring
        · have hone : (a i ∩ a e).card = 1 := le_antisymm (hi i h') hpos
          simp [hone,h']
      _ = ∑ j ∈ a e, ∑ i : Fin s, (if j ∈ a i then p i else 0) := sum_comm
      _ = ∑ _j ∈ a e, (1:ℝ) := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [← sum_filter,hl j hj]
      _ = 4 := by simp [he]
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∑ i ∈ U, p i * 3 := by
      refine sum_le_sum (fun i h => ?_)
      have hpos := card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (mem_filter.mp h).2)
      have hle := (card_sdiff_add_card_inter (a i) (a e)).le.trans (hc i)
      have ht : (a i \ a e).card ≤ 3 := by omega
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (hp i)
    _ = (∑ i ∈ U, p i) * 3 := (sum_mul _ _ _).symm
    _ ≤ 12 := by linarith only [hm,hp e]

end
end ReinasPaso
