import ReinasNewton.UniformeMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

theorem radioUniforme : LeyRadioUniforme := by
  intro C A n hc ha hca k
  have hn := (mul_pos hc ha).trans_le hca
  induction k with
  | zero => simp [radioInicio]
  | succ k ih =>
    have h₀ : 0 ≤ radioFirme C A n k :=
      div_nonneg (coefFirmePos hc ha k).le (by positivity)
    rw [radioPaso]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ ih 2) hc.le).trans ?_
    have he : ((2^k : ℕ)+1)*2 = (2^(k+1)+1)+1 := by
      rw [pow_succ (2:ℕ) k]
      omega
    rw [div_pow,←mul_div_assoc,←pow_mul,he,pow_succ (n:ℝ) (2^(k+1)+1),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca ha.le)
      (pow_nonneg hn.le ((2^(k+1):ℕ)+1))
    linarith only [h]

theorem tasaUniforme : ReinasNewton.LeyUniforme := by
  intro F hf hg
  obtain ⟨A,ha,hi⟩ := inicialFisico hf hg
  obtain ⟨C,hc,ht⟩ := tasaFirme bajoPos altoPos
  obtain ⟨m,_,hm⟩ := ht ha
  obtain ⟨r,hr⟩ := exists_nat_gt (C*A)
  refine ⟨A,max 128 (max m r),ha,le_max_left _ _,?_⟩
  intro n hn Y hY x hx heq k i
  obtain ⟨hn₀,hn₁,hn₂⟩ := (show 128 ≤ n ∧ m ≤ n ∧ r ≤ n by omega)
  obtain ⟨y,_,hy,hc',hd,hs,hz⟩ := hi n hn₀
  have h₀ : Y 0 = levanta y := hY.1.trans (congrArg levanta (logInicio hy hc' hd hs))
  have init : ∀ j, |Y 0 j - levanta x j| ≤ A/(n:ℝ)^2 := by
    rw [h₀]
    exact (hz x hx heq).2.2
  obtain ⟨hsup,hiter⟩ := hm n hn₁ k
  have hu := hiter (raizTabla hx) (bandaLevanta hx) hY.2 init i
  have hca : C*A ≤ (n:ℝ) := hr.le.trans (by exact_mod_cast hn₂)
  exact ⟨hu.trans (radioUniforme hc ha hca k),hu.trans hsup⟩

theorem saltoUniforme : LeySaltoUniforme := by
  intro F Y hf hg hy
  obtain ⟨A,N,ha,hN,h⟩ := tasaUniforme hf hg
  have hu := altoPos
  refine ⟨alto * Real.exp 1 * Real.exp 1 * (2*A)^2,N,by positivity,hN,?_⟩
  intro n he k i
  have hn : 0 < n := by omega
  have hreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x,⟨hx,hc⟩,_⟩ := unaTabla n (hN.trans he)
  have hk := h n he (Y n) (hy n hn) x hx hc
  obtain ⟨h₁,h₁'⟩ := hk k i
  obtain ⟨h₂,h₂'⟩ := hk (k+1) i
  have ht := abs_sub_le (Y n k i) (levanta x i) (Y n (k+1) i)
  rw [abs_sub_comm (levanta x i)] at ht
  have herr : |Y n k i - Y n (k+1) i| ≤ (2*A)/(n:ℝ)^((2^k:ℕ)+1) := by
    rw [two_mul,add_div]
    exact ht.trans (add_le_add h₁ (h₂.trans
      (div_le_div_of_nonneg_left ha.le (by positivity)
        (pow_le_pow_right₀ hreal (by rw [pow_succ (2:ℕ) k];omega)))))
  have hone : |Y n k i - Y n (k+1) i| ≤ 1 := by linarith only [ht,h₁',h₂']
  have htop : Real.exp (Y n (k+1) i) ∈ Set.Icc (0:ℝ) (alto * Real.exp 1) := by
    refine ⟨(Real.exp_pos _).le,?_⟩
    have e : Y n (k+1) i ≤ levanta x i + 1 := by linarith only [(abs_le.mp h₂').2]
    apply (Real.exp_le_exp.mpr e).trans
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (bandaLevanta hx i).2 (Real.exp_pos _).le
  have hbr := (restoNewtonExp htop (abs_nonneg _) hone le_rfl).2
  refine ⟨hbr.1,hbr.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) herr 2)
    (show 0 ≤ alto * Real.exp 1 * Real.exp 1 by positivity)).trans
  rw [div_pow,← mul_div_assoc,←pow_mul,Nat.mul_comm 2 ((2^k:ℕ)+1)]

theorem cambioUniforme : LeyCambio := by
  intro F Y hf hg hy
  obtain ⟨C,N,hC,hN,h⟩ := saltoUniforme hf hg hy
  refine ⟨2*C,N,by positivity,hN,?_⟩
  intro b k n he
  have hn : 0 < n := by omega
  unfold cambio respuesta toma
  by_cases hb : b.lado n
  · rw [dif_pos hb,dif_pos hb,vistaResta,vistaLineal hn (hy n hn) 0]
    have hv := vistaCota (by positivity : 0 ≤ C/(n:ℝ)^(2*((2^k:ℕ)+1))) hn
      (b.et hb) _ (h n he k)
    rw [vistaResta,vistaResta,vistaLineal hn (hy n hn) k,←mul_div_assoc] at hv
    convert hv using 1
    ring
  rw [dif_neg hb,dif_neg hb,sub_zero]
  exact ⟨le_rfl,by positivity⟩

end
end ReinasNewton
