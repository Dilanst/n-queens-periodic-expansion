import ReinasC2Cambio

/-! Corte y escala de la llegada a segundo orden. -/
namespace ReinasC2Soportes.Paso
noncomputable section

theorem peso (n : ℕ) : ReinasInserta.pesoOrden n 2 1 = 1/(n:ℝ)^3 := by
  rw [ReinasInserta.pesoOrden, Real.rpow_neg (Nat.cast_nonneg n),
    show (1:ℝ)*((↑(2:ℕ):ℝ)+1) = (↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, one_div]

theorem largo (n : ℕ) : ReinasRealiza.Empalme.largo n 2 1 = 5*Nat.clog 2 n := by
  rw [ReinasRealiza.Empalme.largo,
    show (1:ℝ)*((↑(2:ℕ):ℝ)+1) = (↑(3:ℕ):ℝ) by norm_num, Nat.ceil_natCast]
  exact Nat.mul_comm _ _

variable {x y z B : ℝ} {n : ℕ}

theorem techo (hn : 0 < n) :
    (2/(n:ℝ))*(1/(n:ℝ)^3) ≤ 2/(n:ℝ)^3 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (2:ℝ)/n ≤ 2 := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by linarith only [hp])
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_right hq (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^3)

theorem ancho (hn : 0 < n) (hx : 0 < x)
    (he : |Real.log x - z| ≤ (2/(n:ℝ))*(1/(n:ℝ)^3)) (hy : |y-z| ≤ B/(n:ℝ)^3) :
    Real.exp (y-(B+2)/(n:ℝ)^3) ≤ x ∧ x ≤ Real.exp (y+(B+2)/(n:ℝ)^3) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans (techo hn))
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  rw [← Real.le_log_iff_exp_le hx, ← Real.log_le_iff_le_exp hx, add_div]
  exact ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩

theorem regreso (hn : 0 < n) (hx : 0 < x)
    (he : |Real.log x - z| ≤ (2/(n:ℝ))*(1/(n:ℝ)^3))
    (hy : Real.exp (y-B/(n:ℝ)^3) ≤ x ∧ x ≤ Real.exp (y+B/(n:ℝ)^3)) :
    |y-z| ≤ (B+2)/(n:ℝ)^3 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans (techo hn))
  rw [← Real.le_log_iff_exp_le hx, ← Real.log_le_iff_le_exp hx] at hy
  rw [abs_le, add_div]
  exact ⟨by linarith only [h₁,hy.2], by linarith only [h₂,hy.1]⟩

end
end ReinasC2Soportes.Paso
