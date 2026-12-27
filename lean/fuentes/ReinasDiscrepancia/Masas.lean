import ReinasDiscrepancia.MasasMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem escalon {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) (k : ℕ) :
    0 ≤ x^k-y^k ∧ x^k-y^k ≤ k*(x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x := hy.trans hxy
    have he : x^(k+1)-y^(k+1) = x*(x^k-y^k)+y^k*(x-y) := by ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    have hd := sub_nonneg.mpr hxy
    exact ⟨add_nonneg (mul_nonneg h ih.1) (mul_nonneg (pow_nonneg hy k) hd),
      add_le_add ((mul_le_of_le_one_left ih.1 hx).trans ih.2)
        (mul_le_of_le_one_left hd (pow_le_one₀ hy (hxy.trans hx)))⟩

theorem mezcla : LeyMezcla := by
  intro ι _ d n t A W ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := fraccion n t
  let y := fraccion n (t+1)
  have he : x-y = 1/(n:ℝ) := by
    unfold x y fraccion
    rw [←sub_div,Nat.cast_sub ht.le,Nat.cast_sub ht,Nat.cast_succ]
    ring
  have hxy : y ≤ x := sub_nonneg.mp (by rw [he];positivity)
  have hy : 0 ≤ y := by unfold y fraccion;positivity
  have hx : x ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le n t)
  have hd : 0 ≤ (d:ℝ)/n := by positivity
  calc
    _ ≤ ∑ i, ∑ k, W.w i k * ((d:ℝ)/n) := by
      refine sum_le_sum fun i _ => ?_
      unfold referencia
      rw [←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun k _ => ?_
      have hs := escalon hy hxy hx k.val
      rw [←mul_sub,abs_of_nonneg (mul_nonneg (W.positiva i k) hs.1)]
      apply mul_le_mul_of_nonneg_left _ (W.positiva i k)
      apply hs.2.trans
      rw [he,←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt_succ k.isLt)) hn.le
    _ = (∑ i, ∑ k, W.w i k)*((d:ℝ)/n) := by simp only [sum_mul]
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right W.total hd

theorem errorCajas : LeyErrorPart := by
  intro ι κ _ _ S T I N F G hn h
  have total (R : Finset ι) : (∑ k, observaOblicua R I N k) = (R.card:ℝ)/N := by
    have hp : R.toSet.MapsTo I (univ : Finset κ) := fun _ _ => mem_univ _
    unfold observaOblicua
    rw [card_eq_sum_card_fiberwise hp,Nat.cast_sum,sum_div]
  have mono (k : κ) : observaOblicua T I N k ≤ observaOblicua S I N k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ k, (|observaOblicua S I N k - F k| +
        (observaOblicua S I N k - observaOblicua T I N k) + |F k - G k|) := by
      refine sum_le_sum fun k _ => ?_
      refine (abs_sub_le _ (F k) _).trans (add_le_add ?_ le_rfl)
      rw [←abs_of_nonneg (sub_nonneg.mpr (mono k)), abs_sub_comm (observaOblicua S I N k) (observaOblicua T I N k),add_comm]
      exact abs_sub_le _ (observaOblicua S I N k) _
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,total,total,←sub_div,card_sdiff h,Nat.cast_sub (card_le_card h)]
      rfl
end
end ReinasDiscrepancia
