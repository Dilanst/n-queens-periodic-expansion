import ReinasTaylor.EnunciadosTaylor

namespace ReinasTaylor
open Finset ReinasExistencia

/-- En una celda de longitud 1/n, la normalización por n elimina una
potencia del paso. En el resto se usa que el factorial es al menos uno. -/
theorem puenteLocal (ht : LeyTaylor) : LeyLocal := by
  intro p n m a b M F hF hn t ha hb i hi j hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let x := t + (i:ℝ)/n
  let y := t + ((i+1:ℕ):ℝ)/n
  have hx : a ≤ x := ha.trans (le_add_of_nonneg_right (by positivity))
  have his : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ i
  have him : ((i+1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi
  have hxy : x ≤ y := add_le_add le_rfl (div_le_div_of_nonneg_right his hn'.le)
  have hy : y ≤ b := le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right him hn'.le)) hb
  have paso : y-x = (n:ℝ)⁻¹ := by
    unfold y x
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
    ring
  have escala (k : ℕ) : (n:ℝ)*(y-x)^(k+1) = ((n:ℝ)^k)⁻¹ := by
    rw [paso, pow_succ, mul_left_comm, mul_inv_cancel₀ hn'.ne', mul_one, inv_pow]
  have pol : (n:ℝ) * (poli F j (p-j+1) x y - F j x) =
      celda p n j (muestras F t n i) := by
    unfold poli celda
    rw [sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, add_sub_cancel_right]
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k _
    change (n:ℝ) * (F (j+k+1) x * (y-x)^(k+1) / (Nat.factorial (k+1):ℝ)) =
      F (j+k+1) x / (Nat.factorial (k+1):ℝ) / (n:ℝ)^k
    rw [← mul_div_assoc, mul_left_comm (n:ℝ), escala]
    ring
  have resto := ht hF j (p-j+1) (by omega) x y hx hxy hy
  change |(n:ℝ) * (F j y - F j x) - celda p n j (muestras F t n i)| ≤ _
  rw [← pol, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hn']
  apply (mul_le_mul_of_nonneg_left resto hn'.le).trans
  unfold mon
  rw [mul_left_comm (n:ℝ) M, ← mul_div_assoc, escala, div_eq_mul_inv M]
  apply mul_le_mul_of_nonneg_left _ hF.noNeg
  apply div_le_self (by positivity)
  exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (p-j+1+1))

end ReinasTaylor
