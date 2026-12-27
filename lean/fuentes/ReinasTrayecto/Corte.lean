import ReinasTrayecto.CorteMeta

namespace ReinasTrayecto

theorem corte : LeyCorte := by
  intro b hb hb1
  refine ⟨⌈1/(1-b)⌉₊,?_⟩
  intro n hN hn
  have umbral : 1/(1-b) ≤ (n:ℝ) := Nat.ceil_le.mp hN
  have sobra := (div_le_iff₀ (sub_pos.mpr hb1)).mp umbral
  have sup : ⌈b*(n:ℝ)⌉₊ ≤ n-1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'),Nat.cast_one]
    linarith only [sobra]
  have inf : 0 < ⌈b*(n:ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hb (by exact_mod_cast hn))
  unfold parada
  refine ⟨by omega,by omega,?_⟩
  intro t ht
  exact Nat.ceil_le.mp (by omega)

theorem extremos : LeyExtremos := by
  intro b n m hb hb1 hn hmn hbm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := mul_pos hb hn'
  have inferior := Real.log_le_log hp hbm
  rw [Real.log_mul hb.ne' hn'.ne'] at inferior
  have superior := Real.log_le_log (hp.trans_le hbm) (show (m:ℝ) ≤ (n:ℝ) by exact_mod_cast hmn)
  apply abs_le.mpr
  constructor
  · rw [neg_neg]
    exact le_sub_iff_add_le.mpr inferior
  · exact (sub_nonpos.mpr superior).trans (neg_nonneg.mpr (Real.log_nonpos hb.le hb1))

end ReinasTrayecto
