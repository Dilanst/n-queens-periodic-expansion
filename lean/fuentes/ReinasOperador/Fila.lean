import ReinasOperador.EnunciadosFila
import ReinasOperador.InsercionLocal
import ReinasExistencia.Tablero

namespace ReinasOperador
open Finset ReinasExistencia

theorem filaExacta : LeyFilaExacta := by
  intro n ι κ π i σ t P U p hπ hp
  have h : masa π i * Real.exp (-P) =
      ∑ j ∈ t, Real.exp (U j-P) * (masa σ j * Real.exp (-U j)) := by
    rw [masa_hijos π i σ t hπ, sum_mul]
    refine sum_congr rfl (fun j _ => ?_)
    rw [mul_left_comm (Real.exp (U j-P)), ← Real.exp_add,
      show U j-P + -U j = -P by ring]
  refine ⟨h,h.trans ?_⟩
  refine sum_congr rfl (fun j hj => ?_)
  rw [mul_div_cancel₀ _ (hp j hj).ne']

theorem filaLocal : LeyFilaLocal := by
  intro n N J r t j A s fuera e hn hA hs hx hN hm hd hr he
  let δ := costeIns A J / s^(J+1)
  have h : |fila r t j - 1| ≤ δ := by
    rw [he]
    exact (abs_sum_le_sum_abs _ _).trans (insercionLocal hA hs hN hm hr)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have hmid : 1/2 ≤ fila r t j := by
    change δ ≤ 1/2 at hd
    linarith only [(abs_le.mp h).1,hd]
  have hp : 0 < fila r t j := by linarith only [hmid]
  refine ⟨hp,?_⟩
  calc
    _ ≤ 2*δ := by
      rw [abs_le]
      constructor
      · have hi : (fila r t j)⁻¹ ≤ 2*δ+1 := by
          rw [inv_eq_one_div,div_le_iff₀ hp]
          linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hmid hδ]
        linarith only [hi,Real.one_sub_inv_le_log_of_pos hp]
      · linarith only [(abs_le.mp h).2,hδ,Real.log_le_sub_one_of_pos hp]
    _ ≤ _ := by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have ha : 0 ≤ costeIns A J := by unfold costeIns; positivity
      unfold δ
      rw [← mul_div_assoc, Real.rpow_neg hn'.le, Real.rpow_mul hn'.le,
        show (J:ℝ)+1 = ((J+1:ℕ):ℝ) by simp, Real.rpow_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity)
        (pow_pos (Real.rpow_pos_of_pos hn' _) _) (pow_le_pow_left₀ (by positivity) hx _)

end ReinasOperador
