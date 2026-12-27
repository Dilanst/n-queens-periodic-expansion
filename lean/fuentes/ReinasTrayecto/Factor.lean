import ReinasTrayecto.FactorMeta

namespace ReinasTrayecto

/-- Al pasar de k a k + 1, el cociente de factoriales deja un solo logaritmo. -/
theorem saltoTorres {k : ℕ} (hk : 0 < (k:ℝ)) :
    |baseTorres (k+1) - baseTorres k| ≤ 1 / ((k:ℝ)+1) := by
  have hu : 0 < (k:ℝ)+1 := by positivity
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have he : baseTorres (k+1) - baseTorres k =
      1 - (k:ℝ) * Real.log (((k:ℝ)+1)/k) := by
    unfold baseTorres
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_div hf.ne' (pow_pos hk _).ne', Real.log_pow,
      Real.log_div (mul_pos hu hf).ne' (pow_pos hu _).ne', Real.log_mul hu.ne' hf.ne',
      Real.log_pow, Real.log_div hu.ne' hk.ne']
    push_cast
    ring
  have hq := div_pos hu hk
  have hi : (k:ℝ) * Real.log (((k:ℝ)+1)/k) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hk.le).trans_eq ?_
    field_simp
  rw [he, abs_of_nonneg (sub_nonneg.mpr hi)]
  have lo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) hk.le
  refine (sub_le_sub le_rfl lo).trans_eq ?_
  rw [inv_div]
  field_simp

theorem torreAcotada : LeyTorreAcotada := by
  intro b n m hb hn hmn hbn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm := (mul_pos hb hn').trans_le hbn
  have tramo (k : ℕ) (hk : m ≤ k) :
      |baseTorres m - baseTorres k| ≤ ((k:ℝ)-m)/m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hmk : (m:ℝ) ≤ k := by exact_mod_cast hk
      have hd : (m:ℝ) ≤ (k:ℝ)+1 := hmk.trans (le_add_of_nonneg_right zero_le_one)
      have hs := (saltoTorres (hm.trans_le hmk)).trans (one_div_le_one_div_of_le hm hd)
      rw [abs_sub_comm] at hs
      refine (abs_sub_le _ (baseTorres k) _).trans ((add_le_add ih hs).trans_eq ?_)
      rw [Nat.cast_succ, ← add_div]
      ring
  calc
    _ ≤ ((n:ℝ)-m)/m := tramo n hmn
    _ ≤ (n:ℝ)/m := div_le_div_of_nonneg_right (sub_le_self _ hm.le) hm.le
    _ ≤ 1/b := (div_le_div_iff₀ hm hb).mpr (by rw [one_mul, mul_comm]; exact hbn)

end ReinasTrayecto
