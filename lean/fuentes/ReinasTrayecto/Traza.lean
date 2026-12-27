import ReinasTrayecto.TrazaMeta

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem trazaFisica : LeyTrazaFisica := by
  intro r s n a p g D γ hn hr hD hb he hz Z W
  have hd (i : Fin r) : cruce a univ p i i = 1 := by
    simpa only [cruce, and_self] using he i (mem_univ i)
  constructor
  · calc
      _ = ∑ i, g i ^ 2 / Z := by
        refine sum_congr rfl ?_
        intro i _
        dsimp only [W]
        rw [hd]
        ring
      _ = 1 := by
        rw [← sum_div]
        exact div_self hz
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let P := fun i j => g i * g j / Z
    have hp : (∑ i, ∑ j, (P i j)^2) = 1 := by
      simp only [P, div_pow, mul_pow, ← sum_div, ← mul_sum, ← sum_mul]
      rw [← pow_two]
      exact div_self (pow_ne_zero 2 hz)
    have hc (i j : Fin r) :
        (cruce a univ p i j - (if i = j then 1 else 0))^2 ≤ (D/(n:ℝ))^2 := by
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, hd, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg (D/(n:ℝ))
      · rw [if_neg hij, sub_zero]
        have h0 : 0 ≤ cruce a univ p i j :=
          sum_nonneg fun k _ => hb.pos k (mem_univ k)
        exact pow_le_pow_left₀ h0 (hb.dos i (mem_univ i) j (mem_univ j) hij) 2
    have ht : (∑ _i : Fin r, ∑ _j : Fin r, (D/(n:ℝ))^2) ≤ (6*D)^2 := by
      have hr' : (r : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hr
      have hmul : (r : ℝ) * (D/(n:ℝ)) ≤ 6*D := calc
        _ ≤ 6 * (n : ℝ) * (D/(n:ℝ)) := mul_le_mul_of_nonneg_right hr' (div_nonneg hD hn'.le)
        _ = 6*D := by
          field_simp
          ring
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← pow_two, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hmul 2
    have hs (x y z : ℝ) (h : x^2 ≤ z^2) : (x+y)^2 ≤ 2*(z^2+y^2) := by
      nlinarith only [h, sq_nonneg (x-y)]
    calc
      _ ≤ ∑ i, ∑ j, 2 * ((D/(n:ℝ))^2 + (P i j)^2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        dsimp only [W]
        rw [add_sub_right_comm]
        exact hs _ (P i j) _ (hc i j)
      _ ≤ _ := by
        simp only [← mul_sum, sum_add_distrib, hp]
        linarith only [ht]

end
end ReinasTrayecto
