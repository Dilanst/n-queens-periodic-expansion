import ReinasMascara.BetheMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)}
    {q p : Fin s → ℝ} {g : Fin r → ℝ} {γ : ℝ}

theorem mediaBrecha (hg : brecha a univ univ q g γ)
    (h : ∀ i, q i / 2 ≤ p i) : brecha a univ univ p g (γ/2) := by
  intro v hv
  calc
    _ = (1/2 : ℝ) * (γ * ∑ j, (v j)^2) := by ring
    _ ≤ (1/2 : ℝ) * energia a univ q v :=
      mul_le_mul_of_nonneg_left (hg v hv) (by norm_num)
    _ ≤ _ := by
      unfold energia
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc,one_div,inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem perturba : LeyPerturba := by
  intro r s a q x g δ γ hδ hd hq he h
  have hb : ∀ i, q i / 2 ≤ x i := by
    intro i
    have hi := hq.pos i (mem_univ _)
    have h' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-3*δ by linarith only [hd]) hi
    linarith only [h',(h i).1]
  refine ⟨fun i hi => (div_nonneg (hq.pos i hi) (by norm_num : (0:ℝ) ≤ 2)).trans (hb i), hq.corta, hq.vive,
    hq.nula, hq.sim, ?_, ?_, mediaBrecha hq.gap hb⟩
  · intro j hj
    have hm : margen a univ q j = 1 := he _ hj
    constructor
    · calc
        _ = (1-3*δ) * margen a univ q j := by rw [hm,mul_one]
        _ ≤ _ := by
          unfold margen
          rw [mul_sum]
          exact sum_le_sum fun i _ => (h i).1
    · exact le_trans (show margen a univ x j ≤ margen a univ q j from
        sum_le_sum fun i _ => (h i).2) hm.le
  · intro j hj k hk hjk
    have hu : cruce a univ x j k ≤ cruce a univ q j k :=
      sum_le_sum fun i _ => (h i).2
    exact hu.trans ((hq.dos j hj k hk hjk).trans (by linarith only [hδ]))

theorem repone : LeyRepone := by
  intro r s a q p g δ γ hδ hq he h
  refine ⟨fun i hi => (div_nonneg (hq.pos i hi) (by norm_num : (0:ℝ) ≤ 2)).trans (h i).1, hq.corta,
    hq.vive, hq.nula, hq.sim, ?_, ?_, mediaBrecha hq.gap fun i => (h i).1⟩
  · intro j hj
    rw [show margen a univ p j = 1 from he _ hj]
    exact ⟨by linarith only [hδ], le_rfl⟩
  · intro j hj k hk hjk
    calc
      _ ≤ 2 * cruce a univ q j k := by
        unfold cruce
        rw [mul_sum]
        exact sum_le_sum fun i _ => (h i).2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq.dos j hj k hk hjk) (by norm_num)

theorem cruces : LeyCruces := by
  intro r s a q δ hδ hd hi j k hjk
  let T := (univ : Finset (Fin s)).filter fun i => j ∈ a i ∧ k ∈ a i
  have hsub (i) (h : i ∈ T) : ({j,k} : Finset (Fin r)) ⊆ a i := by
    obtain ⟨hj,hk⟩ := (mem_filter.mp h).2
    intro t ht
    rw [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hj
    · exact hk
  have hcard : ({j,k} : Finset (Fin r)).card = 2 := by simp [hjk]
  change (∑ i ∈ T, q i) ≤ δ
  by_cases ht : T.Nonempty
  · obtain ⟨i,h⟩ := ht
    rw [sum_eq_single_of_mem i h]
    · apply hd
      rw [← hcard]
      exact card_le_card (hsub i h)
    · intro l hl hne
      have hu : ({j,k} : Finset (Fin r)) ⊆ a l ∩ a i :=
        fun _ hx => mem_inter.mpr ⟨hsub l hl hx,hsub i h hx⟩
      have hm := (card_le_card hu).trans (hi l i hne)
      rw [hcard] at hm
      omega
  · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
    exact hδ

end
end ReinasMascara
