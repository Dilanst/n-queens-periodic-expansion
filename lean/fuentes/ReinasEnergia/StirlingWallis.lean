import ReinasEnergia.StirlingTrig

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


theorem positivoWallis (j : ℕ) : 0 < valorWallis j := by
  match j with
  | 0 => exact anguloPos
  | 1 => exact one_pos
  | j+2 =>
    rw [valorWallis]
    exact div_pos (mul_pos (positivoWallis j) (by positivity)) (by positivity)

theorem decreceWallis (j : ℕ) : valorWallis (j+1) ≤ valorWallis j := by
  apply intOrden (integralWallis (j+1)) (integralWallis j)
  intro t ht
  have h0 : 0 ≤ sen t := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg anguloPos.le ht.1)
    ((mul_le_of_le_one_right anguloPos.le ht.2).trans (by unfold angulo; linarith [Real.pi_pos]))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg h0 _)
    (Real.sin_le_one _)) anguloPos.le

theorem productoWallis (j : ℕ) :
    ((j:ℝ)+1)*valorWallis j * valorWallis (j+1) = angulo := by
  induction j with
  | zero => simp [valorWallis]
  | succ j ih =>
    rw [show j+1+1=j+2 from rfl, show valorWallis (j+2) = valorWallis j * ((j:ℝ)+1)/((j:ℝ)+2) from rfl, ← ih]
    push_cast
    field_simp
    ring

theorem encierraWallis (n : ℕ) (hn : 0 < n) :
    (2*(n:ℝ)) * (valorWallis (2*n))^2 ≤ angulo ∧
    angulo ≤ (2*(n:ℝ)+1)*(valorWallis (2*n))^2 := by
  have lb : ∀ j : ℕ, ((j:ℝ)+1)*valorWallis (j+1)^2 ≤ angulo := by
    intro j
    rw [← productoWallis j, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decreceWallis j)
      (by positivity)) (positivoWallis _).le
  have ub : ∀ j : ℕ, angulo ≤ ((j:ℝ)+1)*valorWallis j^2 := by
    intro j
    rw [← productoWallis j, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (decreceWallis j)
      (mul_nonneg (by positivity) (positivoWallis _).le)
  have l := lb (2*n-1)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at l
  push_cast at l
  exact ⟨l,by simpa using ub (2*n)⟩

theorem factorialWallis (n : ℕ) :
    valorWallis (2*n) = angulo * (((2*n).factorial:ℝ) /
      ((4:ℝ)^n * ((n.factorial:ℝ))^2)) := by
  induction n with
  | zero => simp [valorWallis]
  | succ n ih =>
    rw [Nat.mul_succ, show valorWallis (2*n+2) = valorWallis (2*n) * (((2*n:ℕ):ℝ)+1)/(((2*n:ℕ):ℝ)+2) from rfl, ih, Nat.factorial_succ,
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring

theorem logFact {n : ℕ} (hn : 0 < n) :
    restoInicial n = (n:ℝ) + Real.log (n.factorial:ℝ) -
      (n:ℝ)*Real.log (n:ℝ) - Real.log (n:ℝ)/2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [restoInicial, Real.log_div hp.ne' (pow_pos h _).ne', Real.log_pow]
  ring

theorem logWallis (n : ℕ) (hn : 0 < n) :
    Real.log (2*(n:ℝ) * (valorWallis (2*n))^2) =
      2 * restoInicial (2*n) - 4 * restoInicial n + 2*Real.log 2 + 2*Real.log angulo := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp' : 0 < ((2*n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [logFact hn, logFact (by omega : 0 < 2*n), Real.log_mul
    (by positivity) (pow_pos (positivoWallis _) _).ne', Real.log_pow, factorialWallis,
    Real.log_mul anguloPos.ne' (by positivity), Real.log_div hp'.ne' (by positivity),
    Real.log_mul (show (4:ℝ)^n ≠ 0 by positivity) (by positivity), Real.log_pow, Real.log_pow,
    show Real.log 4 = 2*Real.log 2 by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow];norm_num]
  push_cast
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne']
  ring

end
end ReinasEnergia
