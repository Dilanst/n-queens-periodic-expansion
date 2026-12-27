import ReinasExistencia.EnunciadosLog

namespace ReinasExistencia

theorem deslog {x δ : ℝ} (hx : 0 < x) (hd : δ ≤ 1/2) (h : |Real.log x| ≤ δ) :
    |x - 1| ≤ 2*δ := by
  have hδ := (abs_nonneg _).trans h
  obtain ⟨lo, hi⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · linarith only [hδ, lo, Real.log_le_sub_one_of_pos hx]
  · have cota := mul_le_mul_of_nonneg_right
      ((Real.one_sub_inv_le_log_of_pos hx).trans hi) hx.le
    rw [sub_mul, one_mul, inv_mul_cancel₀ hx.ne'] at cota
    have hx2 : x ≤ 2 := by
      linarith only [cota, mul_le_mul_of_nonneg_right hd hx.le]
    exact cota.trans ((mul_le_mul_of_nonneg_left hx2 hδ).trans_eq (mul_comm δ 2))

theorem deslogPeso {x P δ : ℝ} (hx : 0 < x) (hd : δ ≤ 1/2) (h : |Real.log x - P| ≤ δ) :
    |x * Real.exp (-P) - 1| ≤ 2*δ := by
  apply deslog (mul_pos hx (Real.exp_pos (-P))) hd
  rw [Real.log_mul hx.ne' (Real.exp_pos (-P)).ne', Real.log_exp, ← sub_eq_add_neg]
  exact h

theorem deslogTrayecto {x y δ : ℝ} (hx : 0 < x) (hd : δ ≤ 1/2) (h : |Real.log x - y| ≤ δ) :
    |x / Real.exp y - 1| ≤ 2*δ := by
  rw [div_eq_mul_inv, ← Real.exp_neg]
  exact deslogPeso hx hd h

#check (@deslog : Deslog)
#check (@deslogPeso : DeslogPeso)
#check (@deslogTrayecto : DeslogTrayecto)

end ReinasExistencia
