import ReinasEmpareja

/-! B6. Una cota absoluta común a todas las longitudes de prescripción.
La estimación relativa del paso sólo se necesita en el segmento corto. -/
namespace ReinasNexos.Extiende
open Finset
open ReinasEmpareja.Local (Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {s : ℕ} {C K L α : ℝ} {A : Finset (Fin s × Fin s)}
    {Dg : (Fin s × Fin s) → (Fin s × Fin s) → Prop}
    {D : Fin s → Fin s → ℝ} {P : Finset (Fin s × Fin s) → ℝ}

theorem paso (h : Cotas A Dg D P C K α) (hs : 0 < (s:ℝ))
    (hk : 0 < K) (hc : 0 < C) (hL : 0 < L)
    (hD : ∀ i j, |D i j| ≤ C/s)
    (hstep : ∀ (T : Finset (Fin s × Fin s)) (i j : Fin s),
      L*((T.card:ℝ)+1) ≤ s → i ∉ T.image Prod.fst → j ∉ T.image Prod.snd →
      |P (insert (i,j) T) - D i j * P T| ≤ (L*((T.card:ℝ)+1)/s) * (D i j * P T))
    (T : Finset (Fin s × Fin s)) (i j : Fin s)
    (hi : i ∉ T.image Prod.fst) (hj : j ∉ T.image Prod.snd) :
    |P (insert (i,j) T) - D i j * P T| ≤
      (2*L*((T.card:ℝ)+1)/s) * ((K+C)/s)^(T.card+1) := by
  have hb : 0 ≤ (K+C)/s := by positivity
  have hK : K/s ≤ (K+C)/s := div_le_div_of_nonneg_right (by linarith) hs.le
  have hC : C/s ≤ (K+C)/s := div_le_div_of_nonneg_right (by linarith) hs.le
  have hpow (S : Finset (Fin s × Fin s)) : |P S| ≤ ((K+C)/s)^S.card :=
    (h.todas S).trans (pow_le_pow_left₀ (div_nonneg hk.le hs.le) hK _)
  have hprod : |D i j * P T| ≤ ((K+C)/s)^(T.card+1) := by
    rw [abs_mul,pow_succ']
    exact mul_le_mul ((hD i j).trans hC) (hpow T) (abs_nonneg _) hb
  have hp : 0 ≤ L*((T.card:ℝ)+1) := by positivity
  by_cases ht : L*((T.card:ℝ)+1) ≤ s
  · refine (hstep T i j ht hi hj).trans ?_
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprod)
      (div_nonneg hp hs.le)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hp])
      hs.le) (pow_nonneg hb _)
  · have hn : (i,j) ∉ T := fun ht' => hi (mem_image_of_mem Prod.fst ht')
    have hnew := hpow (insert (i,j) T)
    rw [card_insert_of_not_mem hn] at hnew
    have hfac : 2 ≤ 2*L*((T.card:ℝ)+1)/s := (le_div_iff₀ hs).mpr (by linarith only [ht])
    calc
      _ ≤ |P (insert (i,j) T)| + |D i j * P T| := abs_sub _ _
      _ ≤ ((K+C)/s)^(T.card+1) + ((K+C)/s)^(T.card+1) := add_le_add hnew hprod
      _ = 2 * ((K+C)/s)^(T.card+1) := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac (pow_nonneg hb _)

end
end ReinasNexos.Extiende
