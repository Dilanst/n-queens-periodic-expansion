import ReinasC2Cambio

/-! Estabilidad de las dos sumas firmadas sobre una cara corta. -/
namespace ReinasC2Soportes.Log
open Finset
noncomputable section
set_option maxHeartbeats 2100000

variable {ι : Type} [DecidableEq ι] {A : Finset ι}
  {f g : Finset ι → ℝ} {a ε : ℝ}

theorem geometrica (ha : 0 ≤ a) (k : ℕ) :
    (1 - (k:ℝ)*a)*(1+a)^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ', ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) k)) ih
    linarith only [show 0 ≤ ((k:ℝ)+1)*a^2 by positivity]

theorem reserva (ha : 0 ≤ a) (hc : (A.card:ℝ)*a ≤ 1/8) :
    (∑ U ∈ A.powerset.erase ∅, a^U.card) ≤ 1/7 := by
  have h0 : (∅ : Finset ι) ∈ A.powerset := by simp
  have total : (∑ U ∈ A.powerset, a^U.card) = (1+a)^A.card := by
    simpa only [Finset.prod_const] using (Finset.prod_one_add (f:=fun _ => a) A).symm
  rw [sum_erase_eq_sub h0,total,card_empty,pow_zero]
  have h := (mul_le_mul_of_nonneg_right
    (show (7:ℝ)/8 ≤ 1 - (A.card:ℝ)*a by linarith only [hc])
    (pow_nonneg (show 0 ≤ 1+a by positivity) A.card)).trans (geometrica ha A.card)
  linarith only [h]

theorem margenes (ha : 0 ≤ a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : (A.card:ℝ)*a ≤ 1/8) (hv : g ∅ = 1) (hf : f ∅ = 1)
    (hp : ∀ U ⊆ A, |g U| ≤ a^U.card ∧ |f U - g U| ≤ a^U.card * ε) :
    |(∑ U ∈ A.powerset, f U) - 1| ≤ 2/7 ∧
    |(∑ U ∈ A.powerset, g U) - 1| ≤ 1/7 ∧
    |(∑ U ∈ A.powerset, f U) - ∑ U ∈ A.powerset, g U| ≤ (1/7)*ε := by
  have h0 : (∅ : Finset ι) ∈ A.powerset := by simp
  have h1 : |(∑ U ∈ A.powerset, g U) - 1| ≤ 1/7 := by
    conv_lhs => rw [← hv, ← sum_erase_eq_sub h0]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (reserva ha hc))
    exact sum_le_sum fun U hU => (hp U (mem_powerset.mp (mem_erase.mp hU).2)).1
  have h2 : |(∑ U ∈ A.powerset, f U) - ∑ U ∈ A.powerset, g U| ≤ (1/7)*ε := by
    have h : (∑ U ∈ A.powerset.erase ∅, (f U - g U)) =
        (∑ U ∈ A.powerset, f U) - ∑ U ∈ A.powerset, g U := by
      rw [sum_erase_eq_sub h0,hf,hv,sub_self,sub_zero,sum_sub_distrib]
    rw [← h]
    refine (abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (reserva ha hc) he))
    rw [sum_mul]
    exact sum_le_sum fun U hU => (hp U (mem_powerset.mp (mem_erase.mp hU).2)).2
  refine ⟨?_, h1, h2⟩
  exact (abs_sub_le _ (∑ U ∈ A.powerset, g U) _).trans (by linarith only [h1,h2,he'])

theorem positivas (ha : 0 ≤ a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : (A.card:ℝ)*a ≤ 1/8) (hv : g ∅ = 1) (hf : f ∅ = 1)
    (hp : ∀ U ⊆ A, |g U| ≤ a^U.card ∧ |f U - g U| ≤ a^U.card * ε) :
    0 < (∑ U ∈ A.powerset, f U) ∧ 0 < (∑ U ∈ A.powerset, g U) := by
  obtain ⟨h1, h2, _⟩ := margenes ha he he' hc hv hf hp
  exact ⟨by linarith only [(abs_le.mp h1).1], by linarith only [(abs_le.mp h2).1]⟩

theorem fina (ha : 0 ≤ a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : (A.card:ℝ)*a ≤ 1/8) (hv : g ∅ = 1) (hf : f ∅ = 1)
    (hp : ∀ U ⊆ A, |g U| ≤ a^U.card ∧ |f U - g U| ≤ a^U.card * ε) :
    |Real.log (∑ U ∈ A.powerset, f U) - Real.log (∑ U ∈ A.powerset, g U)| ≤ (2/7)*ε := by
  obtain ⟨h1,h2,h3⟩ := margenes ha he he' hc hv hf hp
  have h := ReinasUnion.Llegada.dos (h1.trans (by norm_num)) (h2.trans (by norm_num))
  have hx (x : ℝ) : 1 + (x - 1) = x := by ring
  have hxy (x y : ℝ) : x - 1 - (y - 1) = x - y := by ring
  rw [hx,hx,hxy] at h
  linarith only [h,h3]

theorem compara (ha : 0 ≤ a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : (A.card:ℝ)*a ≤ 1/8) (hv : g ∅ = 1) (hf : f ∅ = 1)
    (hp : ∀ U ⊆ A, |g U| ≤ a^U.card ∧ |f U - g U| ≤ a^U.card * ε) :
    |Real.log (∑ U ∈ A.powerset, f U) - Real.log (∑ U ∈ A.powerset, g U)| ≤ 4*ε :=
  (fina ha he he' hc hv hf hp).trans (mul_le_mul_of_nonneg_right (by norm_num) he)

end
end ReinasC2Soportes.Log
