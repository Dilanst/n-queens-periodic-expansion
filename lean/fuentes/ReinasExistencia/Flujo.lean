import ReinasExistencia.EnunciadosFlujo

namespace ReinasExistencia

/-- Al agrupar cada nivel por sus padres, el error local se pondera por
la masa de cada padre. La inducción acota esa masa total en cada nivel. -/
theorem controlFlujo : LeyFlujo := by
  intro ι inst T s P padre p δ hδ hs h0 hpadre hlocal
  let ε := δ / (2 * ((T:ℝ)+1))
  let w (t : ℕ) (i : ι) := Real.exp (P t i - p)
  let S (t : ℕ) := ∑ i ∈ s t, w t i
  let F (t : ℕ) (i : ι) :=
    ∑ j ∈ (s (t+1)).filter (fun j => padre t j = i), Real.exp (P (t+1) j - P t i)
  change S 0 = 1 at h0
  have hden : 0 < 2 * ((T:ℝ)+1) := by positivity
  have hε : 0 ≤ ε := div_nonneg hδ hden.le
  have cota (t : ℕ) (ht : t ≤ T) : 2 * (t:ℝ) * ε ≤ δ := by
    have ht' : (t:ℝ) ≤ (T:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ 2 * ((T:ℝ)+1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith only [ht']) hε
      _ = δ := mul_div_cancel₀ _ hden.ne'

  have agrupa (t : ℕ) (ht : t < T) : S (t+1) = ∑ i ∈ s t, w t i * F t i := by
    unfold S
    rw [← Finset.sum_fiberwise_of_maps_to (hpadre t ht) (w (t+1))]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold w
    rw [← Real.exp_add, show P t i - p + (P (t+1) j - P t i) = P (t+1) j - p by ring]

  have paso (t : ℕ) (ht : t < T) : |S (t+1) - S t| ≤ S t * ε := by
    have dif : S (t+1) - S t = ∑ i ∈ s t, w t i * (F t i - 1) := by
      rw [agrupa t ht]
      unfold S
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [dif]
    calc
      _ ≤ ∑ i ∈ s t, |w t i * (F t i - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s t, w t i * ε := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hw : 0 ≤ w t i := (Real.exp_pos _).le
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hlocal t ht i hi) hw
      _ = S t * ε := (Finset.sum_mul _ _ _).symm

  have acumulada (t : ℕ) (ht : t ≤ T) : |S t - 1| ≤ 2 * (t:ℝ) * ε := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have ht' : t < T := ht
      have hi := ih ht'.le
      have hmasa : S t ≤ 2 := by
        linarith only [(abs_le.mp hi).2, cota t ht'.le, hs]
      calc
        _ ≤ |S (t+1) - S t| + |S t - 1| := abs_sub_le _ _ _
        _ ≤ 2 * ε + 2 * (t:ℝ) * ε :=
          add_le_add ((paso t ht').trans (mul_le_mul_of_nonneg_right hmasa hε)) hi
        _ = 2 * (t.succ:ℝ) * ε := by rw [Nat.cast_succ]; ring
  exact (acumulada T le_rfl).trans (cota T le_rfl)

end ReinasExistencia
