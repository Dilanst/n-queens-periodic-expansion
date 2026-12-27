import ReinasNewton.FirmeTasaMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor
noncomputable section
set_option maxHeartbeats 1200000
variable {C A : ℝ}

theorem coefFirmePos (hc : 0 < C) (ha : 0 < A) (k : ℕ) :
    0 < coefItera C A k := by
  induction k with
  | zero => exact ha
  | succ k ih => exact mul_pos hc (pow_pos ih 2)

theorem radioInicio (C A : ℝ) (n : ℕ) : radioFirme C A n 0 = A/(n:ℝ)^2 := by
  simp [radioFirme,coefItera]

theorem radioPaso (C A : ℝ) (n k : ℕ) :
    radioFirme C A n (k+1) = C*(radioFirme C A n k)^2 := by
  simp only [radioFirme,coefItera,pow_succ (2:ℕ) (k+1),pow_mul,div_pow,mul_div_assoc]

/-- Basta comprobar dos desigualdades al inicio. La segunda garantiza que
el radio siguiente sea menor o igual al actual, para todos los pasos. -/
theorem umbralFirme (hc : 0 < C) (ha : 0 < A) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ,
      radioFirme C A n k ≤ 1/2 ∧ C*radioFirme C A n k ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*A) (C*A))
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro n hn k
  induction k with
  | zero =>
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
    have h2 : (m:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have h3 : (n:ℝ) ≤ (n:ℝ)^2 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 2)
    have hp := zero_lt_one.trans_le (h1.trans h3)
    obtain ⟨hA,hC⟩ := max_le_iff.mp (hm.le.trans (h2.trans h3))
    rw [radioInicio,div_le_iff₀ hp,←mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact ⟨by linarith only [hA],hC⟩
  | succ k ih =>
    have h0 : 0 ≤ radioFirme C A n k :=
      div_nonneg (coefFirmePos hc ha k).le (by positivity)
    have h : radioFirme C A n (k+1) ≤ radioFirme C A n k := by
      rw [radioPaso,sq,←mul_assoc]
      exact mul_le_of_le_one_left h0 ih.2
    exact ⟨h.trans ih.1,(mul_le_mul_of_nonneg_left h hc.le).trans ih.2⟩

theorem tasaFirme : LeyTasaFirme := by
  intro L U hl hu
  obtain ⟨C,hc,paso⟩ := newtonFirme hl hu
  refine ⟨C,hc,?_⟩
  intro A ha
  obtain ⟨N,hN,hr⟩ := umbralFirme hc ha
  refine ⟨N,hN,?_⟩
  intro n hn k
  refine ⟨(hr n hn k).1,?_⟩
  intro b x Y hx hx' hY h0
  induction k with
  | zero => rwa [radioInicio]
  | succ k ih =>
    have hpos : 0 ≤ radioFirme C A n k :=
      div_nonneg (coefFirmePos hc ha k).le (by positivity)
    have hle := (hr n hn k).1.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [radioPaso]
    exact paso (by omega : 0 < n) hx hx' hpos hle ih (hY k)

theorem fuerte : LeyFuerte := by
  intro F hf hn
  obtain ⟨A,ha,hi⟩ := inicialFisico hf hn
  obtain ⟨C,hc,ht⟩ := tasaFirme bajoPos altoPos
  obtain ⟨m,_,hm⟩ := ht ha
  refine ⟨max 128 m,le_max_left _ _,?_⟩
  intro k
  refine ⟨coefItera C A k,(coefFirmePos hc ha k).le,?_⟩
  intro n h Y hY x hx hg i
  obtain ⟨y,_,hr,hc',hd,hs,hz⟩ := hi n (le_of_max_le_left h)
  have h₀ : Y 0 = levanta y := hY.1.trans (congrArg levanta (logInicio hr hc' hd hs))
  have init : ∀ j, |Y 0 j - levanta x j| ≤ A/(n:ℝ)^2 := by
    rw [h₀]
    exact (hz x hx hg).2.2
  obtain ⟨hsup,hiter⟩ := hm n (le_of_max_le_right h) k
  have hu := hiter (raizTabla hx) (bandaLevanta hx) hY.2 init i
  exact ⟨hu,hu.trans hsup⟩

end
end ReinasNewton
