import ReinasExistencia.EnunciadosCola

namespace ReinasExistencia

/-- El término de grado k de la serie de exp da la constante explícita
2 A k! / (c/2)^k para todo n positivo. -/
theorem cola (k : ℕ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ErrorO k (fun n => A * Real.exp (-c*(n:ℝ)) * (1 + Real.exp (c*(n:ℝ)/2))) := by
  let d := c/2
  have hd : 0 < d := half_pos hc
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨2 * A * (k.factorial:ℝ) / d^k, 0, by positivity, ?_⟩
  intro n _ hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx := mul_pos hd hn'
  have hpol : Real.exp (-(d * (n:ℝ))) ≤ (k.factorial:ℝ) / (d * (n:ℝ))^k := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx k),
      one_mul, mul_comm _ (Real.exp _)]
    exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hx.le k)
  have hmitad : c * (n:ℝ) / 2 = d * n := by unfold d; ring
  dsimp only
  rw [hmitad, abs_of_nonneg (by positivity)]
  calc
    _ ≤ A * Real.exp (-c*(n:ℝ)) * (2 * Real.exp (d * n)) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.one_le_exp hx.le]) (by positivity)
    _ = 2 * A * Real.exp (-(d * (n:ℝ))) := by
      rw [show -(d * (n:ℝ)) = -c * n + d * n by unfold d; ring, Real.exp_add]
      ring
    _ ≤ 2 * A * ((k.factorial:ℝ) / (d * (n:ℝ))^k) :=
      mul_le_mul_of_nonneg_left hpol (by positivity)
    _ = 2 * A * (k.factorial:ℝ) / d^k / (n:ℝ)^k := by
      rw [mul_pow, ← mul_div_assoc, div_div]

/-- Basta la cota superior de b en la escala c/2. No se exige una cota inferior. -/
theorem colaSublineal (k : ℕ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (b : ℕ → ℝ) (hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, b n ≤ ε * (n:ℝ)) :
    ErrorO k (fun n => A * Real.exp (-c*(n:ℝ)) * (1 + Real.exp (b n))) := by
  obtain ⟨C, N, hC, hN⟩ := cola k A c hA hc
  obtain ⟨M, hM⟩ := hb (c/2) (half_pos hc)
  refine ⟨C, max N M, hC, ?_⟩
  intro n hm hn
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hm
  have hbn : b n ≤ c * (n:ℝ) / 2 := by linarith only [hM n hnM]
  refine le_trans ?_ (hN n hnN hn)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.exp_le_exp.mpr hbn)) (by positivity)

#check (cola : LeyCola)
#check (colaSublineal : LeyColaSublineal)

end ReinasExistencia
