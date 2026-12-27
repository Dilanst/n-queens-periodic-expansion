import ReinasPaso.LongitudMeta
namespace ReinasPaso
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem objetivosOblicua : LeyObjetivosOblicua := by
  intro κ t F l x h hl
  calc
    _ ≤ ∑ j ∈ t, x^2 * l j := sum_le_sum h
    _ = x^2 * ∑ j ∈ t, l j := (mul_sum _ _ _).symm
    _ ≤ x^2 := mul_le_of_le_one_right (sq_nonneg _) hl

theorem longitudLlegada : LeyLongitudLlegada := by
  intro ι κ _ S t I F m n b ρ hn hb hρ hm hm' hI hΔ hF
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let x := (m:ℝ)/n
  have hbx : b ≤ x := (le_div_iff₀ hn').mpr hm
  have hx : 0 < x := hb.trans_le hbx
  have hsup : x ≤ b + 1/(n:ℝ) := by
    apply (div_le_iff₀ hn').mpr
    rw [add_mul,div_mul_cancel₀ _ hn'.ne']
    exact hm'
  have hcuenta : (S.card:ℝ)/n = ∑ j ∈ t, observaOblicua S I n j := by
    have hpart : S.toSet.MapsTo I t := fun e he => hI e he
    unfold observaOblicua
    rw [card_eq_sum_card_fiberwise hpart,Nat.cast_sum,Finset.sum_div]
  have hdef : (∑ j ∈ t, (observaOblicua S I n j - F j)) ≤ ρ :=
    (sum_le_sum (fun _ _ => le_abs_self _)).trans hΔ
  rw [sum_sub_distrib,← hcuenta] at hdef
  have htotal : (S.card:ℝ)/n ≤ x^2 + ρ := by
    change (∑ j ∈ t, F j) ≤ x^2 at hF
    linarith only [hdef,hF]
  calc
    _ = (S.card:ℝ)/n/x := (div_div_div_cancel_right₀ hn'.ne' _ _).symm
    _ ≤ (x^2+ρ)/x := div_le_div_of_nonneg_right htotal hx.le
    _ = x + ρ/x := by rw [add_div,sq,mul_div_cancel_right₀ _ hx.ne']
    _ ≤ _ := add_le_add hsup (div_le_div_of_nonneg_left hρ hb hbx)

theorem eligeLongitud : LeyEligeLongitud := by
  intro α hα
  let b := min α 1 / 8
  have hb : 0 < b := div_pos (lt_min hα zero_lt_one) (by norm_num)
  have hb1 : b < 1 := by unfold b; linarith only [min_le_right α 1]
  have hba : b ≤ α/8 := by unfold b; linarith only [min_le_left α 1]
  refine ⟨b,hb,hb1,rfl,?_⟩
  intro ε hε
  let ρ := min ε (α*b/4) / 2
  have hρ : 0 < ρ := div_pos (lt_min hε (by positivity)) (by norm_num)
  have hρε : ρ < ε := by unfold ρ; linarith only [hε,min_le_left ε (α*b/4)]
  have hρb : ρ < α*b/4 := by
    unfold ρ
    linarith only [mul_pos hα hb,min_le_right ε (α*b/4)]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(α/4))
  refine ⟨ρ,N+1,hρ,hρε,hρb,Nat.succ_pos _,?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hsmall : 1/(n:ℝ) < α/4 := by
    rw [div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < α/4)).mp (hN.trans_le hNn)
  have hd : ρ/b < α/4 := (div_lt_iff₀ hb).mpr (by linarith only [hρb])
  linarith only [hba,hsmall,hd,hα]

theorem cargaOblicua : LeyCargaOblicua := by
  intro ι S p D m α C hC hS hp hD
  have h : (∑ e ∈ S, p e) ≤ C*α := by
    calc
      _ ≤ ∑ _e ∈ S, C / (m:ℝ) := sum_le_sum hp
      _ = C * ((S.card:ℝ)/m) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS hC
  refine ⟨h,?_⟩
  calc
    _ ≤ ∑ e ∈ S, 2 * p e := sum_le_sum hD
    _ = 2 * ∑ e ∈ S, p e := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

end
end ReinasPaso
