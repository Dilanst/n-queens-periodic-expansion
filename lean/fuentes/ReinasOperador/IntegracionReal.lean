import ReinasOperador.EnunciadosIntegracionReal
import ReinasOperador.Hojas
import ReinasGanancia.Area

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia MeasureTheory

/-- Se estima directamente la integral del resto f(t) − f(x). El
intervalo no ordenado permite tratar ambos sentidos del incremento. -/
theorem primitivaReal : LeyPrimitivaReal := by
  intro a b L f hab hf hl x hx ε hε
  have hK : 0 < |L| + 1 := by positivity
  refine ⟨ε / (|L| + 1), div_pos hε hK, ?_⟩
  intro y hy hyx
  have subint (z : ℝ) (hz : z ∈ Icc a b) : IntervalIntegrable f volume a z := by
    apply hf.mono_set
    rw [Set.uIcc_of_le hab]
    exact Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ hz
  have hdiff : ‖∫ t in x..y, f t - f x‖ ≤ ε * |y-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have hseg := Set.uIoc_subset_uIcc ht
    have ht' := Set.uIcc_subset_Icc hx hy hseg
    rw [Real.norm_eq_abs]
    calc
      _ ≤ L * |t-x| := hl x hx t ht'
      _ ≤ (|L| + 1) * |t-x| := mul_le_mul_of_nonneg_right
        ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
      _ ≤ (|L| + 1) * |y-x| :=
        mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hseg) hK.le
      _ ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ hK).mp hyx
  have hxy := (subint x hx).symm.trans (subint y hy)
  rw [intervalIntegral.integral_sub hxy intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (y-x) (f x), Real.norm_eq_abs] at hdiff
  rw [intervalIntegral.integral_interval_sub_left (subint y hy) (subint x hx)]
  exact hdiff

theorem mediaReal : LeyMediaReal := by
  intro a b f hab hf
  have hp := sub_pos.mpr hab
  constructor
  · intro D hc
    have h : ‖∫ t in a..b, f t‖ ≤ D * |b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have hm := Set.uIoc_subset_uIcc ht
      rw [Set.uIcc_of_le hab.le] at hm
      rw [Real.norm_eq_abs]
      exact hc _ hm
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    rwa [Real.norm_eq_abs, abs_of_pos hp] at h
  · intro L hl
    have h := primitivaArea (primitivaReal hab.le hf hl) (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le)
    unfold Area at h
    have h' := intPor h (b-a)⁻¹
    rw [div_eq_mul_inv, mul_comm]
    simpa only [inv_mul_cancel_left₀ hp.ne', intervalIntegral.integral_same, sub_zero] using h'

/-- Cada una de las 6n medias pesa 1/n. La anchura de la hoja se
cancela al pasar al intervalo local de anchura anchoHoja j / n. -/
theorem integracionReal : LeyIntegracionReal := by
  intro n hn F q hf hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw (j : Fin 6) : 0 < anchoHoja j := by unfold anchoHoja; split <;> norm_num
  have hp (j : Fin 6) (k : ℕ) : bordeCelda n j k < bordeCelda n j (k+1) := by
    apply sub_pos.mp
    rw [(particionHojas n hn j).2.2.1]
    exact div_pos (hw j) hn'
  have hi (j : Fin 6) (k : ℕ) (hk : k < n) :
      IntervalIntegrable (F j) volume (bordeCelda n j k) (bordeCelda n j (k+1)) := by
    apply (hf j).mono_set
    rw [Set.uIcc_of_le (hp j k).le,
      Set.uIcc_of_le (le_add_of_nonneg_right (hw j).le)]
    apply Icc_subset_Icc
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_pos (hw j) hn').le)
    · rw [← (particionHojas n hn j).2.1]
      have hk' : (↑(k+1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' (div_pos (hw j) hn').le)
  let I (j : Fin 6) (k : ℕ) :=
    ∫ x in (bordeCelda n j k)..(bordeCelda n j (k+1)), F j x
  refine ⟨fun i => I i.1 i.2.val / (anchoHoja i.1 / n), ?_, ?_⟩
  · rw [hq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := bordeCelda n j) (hi j)
    rw [(particionHojas n hn j).1, (particionHojas n hn j).2.1] at hadj
    rw [← hadj]
    change (1 / anchoHoja j) * (∑ k ∈ Finset.range n, I j k) =
      1 / (n:ℝ) * ∑ k : Fin n, I j k.val / (anchoHoja j / n)
    rw [← Fin.sum_univ_eq_sum_range (I j), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have h := hw j
    field_simp
  · intro i
    have h := mediaReal (hp i.1 i.2.val) (hi i.1 _ i.2.isLt)
    rw [(particionHojas n hn i.1).2.2.1] at h
    exact h

end ReinasOperador
