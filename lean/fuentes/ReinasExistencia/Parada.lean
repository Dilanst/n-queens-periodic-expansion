import ReinasExistencia.EnunciadosParada

namespace ReinasExistencia

/-- La masa ponderada de las excepciones controla su contribución completa
al error. La cota resultante mantiene la suma normalizada por encima de 1/2. -/
theorem controlParada : LeyParada := by
  intro ι s q P H inst p δ hδ hs hq hw hg hb
  let w (i : ι) := Real.exp (P i - p)
  let r (i : ι) := q i * Real.exp (-P i)
  let b (i : ι) := if H i then (0 : ℝ) else w i * (1 + r i)
  let x := (∑ i ∈ s, q i) * Real.exp (-p)
  change |(∑ i ∈ s, w i) - 1| ≤ δ at hw
  change (∑ i ∈ s, b i) ≤ δ at hb

  have identidad : x - (∑ i ∈ s, w i) = ∑ i ∈ s, w i * (r i - 1) := by
    unfold x
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold w r
    rw [mul_sub, mul_one, mul_left_comm _ (q i), ← Real.exp_add,
      show P i - p + -P i = -p by ring]

  have punto (i : ι) (hi : i ∈ s) : |w i * (r i - 1)| ≤ w i * δ + b i := by
    have hwpos : 0 ≤ w i := (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg hwpos]
    unfold b
    by_cases h : H i
    · rw [if_pos h, add_zero]
      exact mul_le_mul_of_nonneg_left (hg i hi h) hwpos
    · rw [if_neg h]
      have hr : 0 ≤ r i := mul_nonneg (hq i hi) (Real.exp_pos _).le
      have hr' : |r i - 1| ≤ 1 + r i :=
        abs_le.mpr ⟨by linarith only [hr], by linarith only⟩
      exact (mul_le_mul_of_nonneg_left hr' hwpos).trans
        (le_add_of_nonneg_left (mul_nonneg hwpos hδ))

  have hmasa : (∑ i ∈ s, w i) ≤ 2 := by linarith only [(abs_le.mp hw).2, hs]
  have herr : |x - (∑ i ∈ s, w i)| ≤ 3 * δ := by
    rw [identidad]
    calc
      _ ≤ ∑ i ∈ s, |w i * (r i - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, (w i * δ + b i) := Finset.sum_le_sum punto
      _ = (∑ i ∈ s, w i) * δ + (∑ i ∈ s, b i) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 3 * δ := by linarith only [hb, mul_le_mul_of_nonneg_right hmasa hδ]

  have hinf : -(4 * δ) ≤ x - 1 := by
    linarith only [(abs_le.mp herr).1, (abs_le.mp hw).1]
  have hsup : x - 1 ≤ 4 * δ := by
    linarith only [(abs_le.mp herr).2, (abs_le.mp hw).2]
  have hmedio : 1/2 ≤ x := by linarith only [hinf, hs]
  have hx : 0 < x := by linarith only [hmedio]
  have htotal : 0 < ∑ i ∈ s, q i := pos_of_mul_pos_left hx (Real.exp_pos _).le
  refine ⟨htotal, ?_⟩
  have hlog : Real.log x = Real.log (∑ i ∈ s, q i) - p := by
    unfold x
    rw [Real.log_mul htotal.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]
  rw [← hlog, abs_le]
  constructor
  · have hinv : x⁻¹ ≤ 8*δ + 1 := by
      rw [inv_eq_one_div, div_le_iff₀ hx]
      linarith only [hinf, mul_le_mul_of_nonneg_left hmedio hδ]
    linarith only [hinv, Real.one_sub_inv_le_log_of_pos hx]
  · linarith only [hsup, hδ, Real.log_le_sub_one_of_pos hx]

end ReinasExistencia
