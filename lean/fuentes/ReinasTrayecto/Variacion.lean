import ReinasTrayecto.VariacionMeta

namespace ReinasTrayecto
open Finset ReinasPaso

/-- Al retirar celdas, ningún tramo gana masa y la pérdida total se cuenta una sola vez. -/
theorem saltoOblicua {n l : ℕ} {S T : Finset (Finset ℕ)}
    (I : Finset ℕ → Fin l) (hn : 0 < n) (h : T ⊆ S) :
    (∑ k, |observaOblicua T I n k - observaOblicua S I n k|) = ((S \ T).card:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have total (R : Finset (Finset ℕ)) : (∑ k, observaOblicua R I n k) = (R.card:ℝ)/n := by
    have hp : R.toSet.MapsTo I (univ : Finset (Fin l)) := fun _ _ => mem_univ _
    unfold observaOblicua
    rw [card_eq_sum_card_fiberwise hp, Nat.cast_sum, sum_div]
  have mono (k : Fin l) : observaOblicua T I n k ≤ observaOblicua S I n k := by
    unfold observaOblicua
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))) hn'.le
  calc
    _ = ∑ k, (observaOblicua S I n k - observaOblicua T I n k) := by
      refine sum_congr rfl ?_
      intro k _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mono k))]
    _ = _ := by
      rw [sum_sub_distrib, total, total, ← sub_div, card_sdiff h, Nat.cast_sub (card_le_card h)]

theorem variacion : LeyVariacion := by
  intro n l S T I F G hn h hc
  have h3 : ((S \ T).card:ℝ) ≤ 3 := by exact_mod_cast hc
  calc
    _ ≤ ∑ k, (|observaOblicua S I n k - F k| +
        |observaOblicua T I n k - observaOblicua S I n k| + |F k - G k|) := by
      refine sum_le_sum ?_
      intro k _
      refine (abs_sub_le _ (F k) _).trans (add_le_add ?_ le_rfl)
      rw [add_comm]
      exact abs_sub_le _ (observaOblicua S I n k) _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, saltoOblicua I hn h]
      exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _))) le_rfl

end ReinasTrayecto
