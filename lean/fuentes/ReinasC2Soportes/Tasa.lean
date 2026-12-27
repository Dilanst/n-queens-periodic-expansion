import ReinasC2Cambio

/-! El corte logarítmico y el error del menor en los soportes cortos. -/
namespace ReinasC2Soportes.Tasa
open Filter ReinasRealiza.Empalme ReinasTrayecto ReinasInserta
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2200

theorem logaritmo {n : ℕ} (hl : 1 ≤ Real.log n) :
    (Nat.clog 2 n : ℝ) ≤ (1/Real.log 2 + 1)*Real.log n := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ : 0 ≤ Real.log n := zero_le_one.trans hl
  cases hc : Nat.clog 2 n with
  | zero => rw [Nat.cast_zero]; positivity
  | succ k =>
    have h : (2:ℝ)^k < n := by
      exact_mod_cast (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mpr
        (show k < Nat.clog 2 n by omega)
    have hp := Real.log_lt_log (by positivity) h
    rw [Real.log_pow] at hp
    have he : (k:ℝ) ≤ 1/Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2]
      exact hp.le
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add he hl

theorem absorbe {n s d : ℕ} {γ e K : ℝ}
    (hn : 0 < n) (hs : s ≤ n) (he : 0 ≤ e)
    (hl : 1 ≤ Real.log n) (hd : (d:ℝ) ≤ K * Real.log n)
    (h : (4+6*K+e) * (Real.log n)^2 ≤ γ*s) :
    4 * (2:ℝ)^d * (1+(s:ℝ)^2)^d * Real.exp (-γ*s) ≤ (n:ℝ)^(-e) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl' := zero_le_one.trans hl
  have hh : Real.log (n:ℝ) ≤ (Real.log n)^2 := by nlinarith only [hl]
  have h4 : Real.log 4 ≤ 4 * Real.log n ^ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),hl,hh]
  have h2 : Real.log 2 ≤ 2 * Real.log n := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hl]
  have hi : 1 + (s:ℝ)^2 ≤ 2*(n:ℝ)^2 := by
    have ha : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hb : (s:ℝ) ≤ n := by exact_mod_cast hs
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have hx := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  have hq : Real.log 2 + Real.log (1+(s:ℝ)^2) ≤ 6 * Real.log n := by
    linarith only [hx,h2]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_rpow hn']
  linarith only [h4,h,mul_le_mul_of_nonneg_left hh he,
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right hd hl']

theorem tasa {b θ C γ a : ℝ} (hb : 0 < b) (hb1 : b < 1) (hθ : 0 < θ)
    (J : ℕ) (hC : 1 ≤ C) (hγ : 0 < γ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      let d := ReinasRealiza.Empalme.largo n J θ
      let s := n - parada b n
      (d:ℝ) ≤ a*s ∧ (d:ℝ)*(2*Real.exp 1*C/s) ≤ 1/8 ∧
      4*(2:ℝ)^d * (1+(s:ℝ)^2)^d * Real.exp (-γ*s) ≤ ReinasInserta.pesoOrden n J θ := by
  let e := θ*((J:ℝ)+1)
  let K := (1/Real.log 2 + 1)*((2+⌈e⌉₊:ℕ):ℝ)
  let c := 2*Real.exp 1*C
  have hc : 0 ≤ c := by
    have := zero_le_one.trans hC
    unfold c
    positivity
  obtain ⟨N,hN⟩ := ReinasTrayecto.corte hb hb1
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ReinasInserta.potenciaLogFila (mul_pos ha hb) 1 K,
    ReinasInserta.potenciaLogFila hb 1 (8*c*K),
    ReinasInserta.potenciaLogFila (mul_pos hγ hb) 2 (4+6*K+e)] with n hn hn' hl h1 h2 h3
  change 1 ≤ Real.log n at hl
  let s := n - parada b n
  let d := ReinasRealiza.Empalme.largo n J θ
  have hs : b*(n:ℝ) ≤ s := (hN n hn' hn).2.2 _ le_rfl
  have hsp : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hd : (d:ℝ) ≤ K * Real.log n := by
    unfold d ReinasRealiza.Empalme.largo K e
    rw [Nat.cast_mul,mul_right_comm (1/Real.log 2 + 1)]
    exact mul_le_mul_of_nonneg_right (logaritmo hl) (by positivity)
  rw [pow_one,mul_assoc a b] at h1
  rw [pow_one] at h2
  rw [mul_assoc γ] at h3
  refine ⟨hd.trans (h1.trans (mul_le_mul_of_nonneg_left hs ha.le)),?_,?_⟩
  · change (d:ℝ)*(c/s) ≤ 1/8
    rw [← mul_div_assoc, div_le_div_iff₀ hsp (by norm_num), one_mul]
    linarith only [mul_le_mul_of_nonneg_left hd hc,h2,hs]
  exact absorbe (e:=e) hn (Nat.sub_le n _) (by unfold e; positivity) hl hd
    (h3.trans (mul_le_mul_of_nonneg_left hs hγ.le))

end
end ReinasC2Soportes.Tasa
