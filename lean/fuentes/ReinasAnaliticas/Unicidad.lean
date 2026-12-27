import ReinasAnaliticas.EnunciadosEnlace

/-!
# Recuperación y unicidad de los coeficientes periódicos

Para recuperar el término de orden k se retiran sólo los términos anteriores.
Su error, después de multiplicar por n^k, es a lo sumo C/n. Para comparar dos
desarrollos en una clase basta el producto de los periodos de ese orden.
-/

namespace ReinasAnaliticas

theorem recuperacion : Recuperacion := by
  intro R a ha k hk
  obtain ⟨C, N, hC, hCN⟩ := ha.2 k hk
  refine ⟨C, N, hC, ?_⟩
  intro n hN hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ k := pow_pos hn' _
  have ultimo : parcial a k n = parcial a (k-1) n + a k n / (n:ℝ)^k := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    unfold parcial
    rw [Finset.sum_range_succ, Nat.sub_add_cancel hk]
  calc
    |(n:ℝ)^k * (R n - parcial a (k-1) n) - a k n|
        = |(n:ℝ)^k * (R n - parcial a k n)| := by
          conv_rhs => rw [ultimo, ← sub_sub, mul_sub, mul_div_cancel₀ _ hp.ne']
    _ = (n:ℝ)^k * |R n - parcial a k n| := by rw [abs_mul, abs_of_pos hp]
    _ ≤ (n:ℝ)^k * (C/(n:ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_left (hCN n hN hn) hp.le
    _ = C / n := by rw [pow_succ]; field_simp; ring

private theorem repite {f : ℕ → ℝ} {p : ℕ} (hp : Periodo f p) (t r : ℕ) :
    f (r + t * p) = f r := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp (r + t * p), ih]

theorem unicidad : Unicidad := by
  intro R a d ha hd k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have previos (n : ℕ) : parcial a (k-1) n = parcial d (k-1) n := by
      unfold parcial
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih (i+1) (by omega) (by omega)]
    obtain ⟨C, N, _, hC⟩ := recuperacion R a ha k hk
    obtain ⟨D, M, _, hD⟩ := recuperacion R d hd k hk
    obtain ⟨p, hp, haP⟩ := ha.1 k hk
    obtain ⟨q, hq, hdQ⟩ := hd.1 k hk
    funext r
    by_contra h
    have gap : 0 < |a k r - d k r| := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨m, hm⟩ := exists_nat_gt ((C + D) / |a k r - d k r|)
    let t := m + N + M + 1
    let n := r + t * (p * q)
    have ht : t ≤ n := le_trans (Nat.le_mul_of_pos_right t (Nat.mul_pos hp hq))
      (Nat.le_add_left _ _)
    have hmn : m < n := by dsimp [t] at ht; omega
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
    have hA : a k n = a k r := by
      show a k (r + t * (p * q)) = a k r
      rw [Nat.mul_comm p q, ← Nat.mul_assoc, repite haP]
    have hB : d k n = d k r := by
      show d k (r + t * (p * q)) = d k r
      rw [← Nat.mul_assoc, repite hdQ]
    have eA := hC n (by dsimp [t] at ht; omega) hn
    have eD := hD n (by dsimp [t] at ht; omega) hn
    rw [hA, previos n] at eA
    rw [hB] at eD
    have upper : |a k r - d k r| ≤ (C + D) / (n:ℝ) := by
      rw [add_div, abs_le]
      obtain ⟨loA, upA⟩ := abs_le.mp eA
      obtain ⟨loD, upD⟩ := abs_le.mp eD
      constructor <;> linarith only [loA, upA, loD, upD]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have lower := (div_lt_iff₀ gap).mp
      (lt_trans hm (show (m:ℝ) < n by exact_mod_cast hmn))
    rw [mul_comm] at lower
    exact (not_lt_of_ge ((le_div_iff₀ hn').mp upper)) lower

end ReinasAnaliticas
