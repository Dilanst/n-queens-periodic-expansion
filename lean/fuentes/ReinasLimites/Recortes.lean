import ReinasLimites.RecortesMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


theorem radioFila : LeyRadioFila := by
  intro J L hL
  let B := 13+15*(J:ℝ)
  let D := max 4 (max (2*L*B^51) (2*costeIns L J))
  have h4 : 4 ≤ D := le_max_left _ _
  have h1 : 1 ≤ D := by linarith
  have hD : 0 ≤ D := zero_le_one.trans h1
  refine ⟨D,h1,?_⟩
  intro m a s ha hL' hs hm
  let u := (m:ℝ)+1
  have hu : 1 ≤ u := by unfold u; simp
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : D*u^51 ≤ s := by
    have hp : (u^51)^2 ≤ s := by rw [←pow_mul]; exact hm
    have doble (x y z : ℝ) (hx : x^2 ≤ z) (hy : y^2 ≤ z) : x*y ≤ z := by
      nlinarith only [sq_nonneg (x-y), hx, hy]
    exact doble D (u^51) s hs hp
  have hk : 2*costeIns a J ≤ D := by
    refine le_trans (b:=2*costeIns L J) ?_
      ((le_max_right _ _).trans (le_max_right _ _))
    unfold costeIns
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hL' _) (by norm_num)) (by positivity)))
      (by norm_num)
  have hd : D ≤ s := (le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans hs
  have hs' : 1 ≤ s := h1.trans hd
  refine ⟨?_,?_,?_,hk⟩
  · rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num]
    refine le_trans ?_ ht
    exact mul_le_mul h4 ((pow_le_pow_left₀ (by positivity) (by unfold u; simp : (m:ℝ) ≤ u) 2).trans
      (pow_le_pow_right₀ hu (by decide : 2 ≤ 51))) (sq_nonneg _) hD
  · have hmax : (costeMax m J:ℝ) ≤ B*u := by
      unfold costeMax B u
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_nonneg (α:=ℝ) m)]
    calc
      _ ≤ 2*L*(B*u)^51 := mul_le_mul (by linarith)
        (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (by positivity)
      _ = 2*L*B^51*u^51 := by rw [mul_pow, mul_assoc (2*L)]
      _ ≤ D*u^51 := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg hu0 _)
      _ ≤ _ := ht
  · have hf := hk.trans (hd.trans (le_self_pow₀ hs' (Nat.succ_ne_zero J)))
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hs') _)).mpr
    change 2*costeIns a J ≤ s^(J+1) at hf
    linarith only [hf]

theorem filasCortas : LeyFilasCortas := by
  intro D hh
  obtain ⟨l,b,f,σ,hl,hb,hf,hu⟩ := hh
  refine ⟨l,b,f,σ,hl,hb,hf,?_⟩
  intro K J hk hj
  obtain ⟨C,A,c,d,E,L,N,hC,hA,hc,hd,hE,hL,h⟩ := hu K J hk hj
  obtain ⟨R,hR,hr⟩ := radioFila J L hL
  obtain ⟨M,hM⟩ := exists_nat_gt ((R^2)^f⁻¹)
  refine ⟨max R C,A,c,d,E,max M N,hC.trans (le_max_right _ _),hA,hc,hd,hE,?_⟩
  intro n hn hp
  have hn' : R^2 ≤ (n:ℝ)^f := by
    have he : (R^2)^f⁻¹ ≤ (n:ℝ) := hM.le.trans (by exact_mod_cast le_of_max_le_left hn)
    have hw := Real.rpow_le_rpow (by positivity) he hf.le
    rwa [← Real.rpow_mul (sq_nonneg _),inv_mul_cancel₀ hf.ne',Real.rpow_one] at hw
  obtain ⟨hx,hy⟩ := h n (le_of_max_le_right hn) hp
  refine ⟨hx,?_⟩
  intro i hi hi'
  obtain ⟨h1,h2,h3,h4,h5⟩ := hy i hi hi'
  refine ⟨h1,h2,?_,?_,h5⟩
  · intro t ht j hj'
    obtain ⟨m,a,s,e,ha,hl',hs,hm,he,he'⟩ := h3 t ht j hj'
    have hs' := hn'.trans hs
    obtain ⟨hu',hv,hw,hx'⟩ := hr ha hl' hs' hm
    exact ⟨m,a,s,e,ha,(one_le_pow₀ hR).trans hs',hs,hu',hv,hw,
      hx'.trans (le_max_left _ _),he,he'⟩
  · intro j hj' hh'
    obtain ⟨I,z,ht,hz,ht',he⟩ := h4 j hj' hh'
    exact ⟨I,z,ht,hz,ht',he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by unfold costeLlegada; positivity))⟩

end
end ReinasLimites
