import ReinasEnergia.StirlingMeta

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


/-- Derivada relativa, a partir de las dos desigualdades elementales de log. -/
theorem pendienteLog {z : ℝ} (hz : 1 ≤ z) :
    Deriva 0 1 (fun t => Real.log (z+t)) (fun t => (z+t)⁻¹) := by
  intro x hx ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy h
  have X : 1 ≤ z+x := hz.trans (le_add_of_nonneg_right hx.1)
  have Y : 1 ≤ z+y := hz.trans (le_add_of_nonneg_right hy.1)
  have px := zero_lt_one.trans_le X
  have py := zero_lt_one.trans_le Y
  have hq := div_pos py px
  rw [← Real.log_div py.ne' px.ne']
  have id : (z+y)/(z+x) - 1 = (z+x)⁻¹*(y-x) := by field_simp
  have lo := Real.one_sub_inv_le_log_of_pos hq
  have hi := Real.log_le_sub_one_of_pos hq
  have hd : (z+x)⁻¹*(y-x) - (1-((z+y)/(z+x))⁻¹) =
      (y-x)^2/((z+x)*(z+y)) := by field_simp; ring
  have hle := (div_le_self (sq_nonneg (y-x)) (one_le_mul_of_one_le_of_one_le X Y)).trans
    (show (y-x)^2 ≤ ε * |y-x| by
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  rw [abs_le]
  constructor <;> linarith only [lo, hi, hd, id, hle, mul_nonneg hε.le (abs_nonneg (y-x))]

theorem pendienteIdentidad {z : ℝ} :
    Deriva 0 1 (fun t => z+t) (fun _ => 1) := by
  intro t _
  simpa only [sub_neg_eq_add,add_comm] using recta 0 1 t (-z)

theorem pendienteInversa {z : ℝ} (hz : 1 ≤ z) :
    Deriva 0 1 (fun t => (z+t)⁻¹) (fun t => -((z+t)⁻¹)^2) := by
  have hc : Cero 0 1 (z+1) (fun t => z+t) := by
    refine ⟨by linarith, ?_, ?_⟩
    · intro t ht
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ z+t)]
      exact add_le_add le_rfl ht.2
    · intro x _ y _
      rw [add_sub_add_left_eq_sub]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have hs : Separado 0 1 1 (fun t => z+t) := by
    refine ⟨zero_le_one, ?_⟩
    intro t ht
    have h : 1 ≤ z+t := by linarith [ht.1]
    exact ⟨zero_lt_one.trans_le h, inv_le_one_of_one_le₀ h⟩
  simpa only [neg_mul, one_mul, pow_two] using derivaInv hc hs pendienteIdentidad

theorem pendientePotencia {z : ℝ} (hz : 1 ≤ z) (j : ℕ) :
    Deriva 0 1 (fun t => ((z+t)⁻¹)^j)
      (fun t => -(j:ℝ)*((z+t)⁻¹)^(j+1)) := by
  induction j with
  | zero =>
    intro t _
    simpa using fija 0 1 1 t
  | succ j ih =>
    intro x hx
    have h := producto (ih x hx) (pendienteInversa hz x hx)
    change Pend 0 1 (fun y => ((z+y)⁻¹)^(j+1)) x
      (-((j+1:ℕ):ℝ)*((z+x)⁻¹)^(j+1+1))
    rw [show -((j+1:ℕ):ℝ)*((z+x)⁻¹)^(j+1+1) =
       (-(j:ℝ)*((z+x)⁻¹)^(j+1)) * (z+x)⁻¹ + ((z+x)⁻¹)^j * (-((z+x)⁻¹)^2) by
       push_cast; simp only [pow_succ]; ring]
    simpa only [pow_succ _ j] using h

/-- Diferencia hacia atrás de la masa de torres, con 1/2 aislado. -/
theorem diferenciaInicial {n : ℕ} (hn : 0 < n) :
    Integral (fun t => (1/2-t)*(((n:ℝ)+t)⁻¹)^(0+1:ℕ))
      (restoInicial n - restoInicial (n+1)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun t => ((n:ℝ)+1/2)*Real.log (n+t) - t, ?_, ?_⟩
  · intro t ht
    have h := ((pendienteLog hz t ht).por producto ((n:ℝ)+1/2)).resta
      (show Pend 0 1 (fun t => t) t 1 by simpa using recta 0 1 t 0)
    have hpt : 0 < (n:ℝ)+t := add_pos_of_pos_of_nonneg hp ht.1
    dsimp only
    rw [show (1/2-t)*(((n:ℝ)+t)⁻¹)^(0+1:ℕ) =
        ((n:ℝ)+1/2)*((n:ℝ)+t)⁻¹ - 1 by rw [pow_one]; field_simp; ring]
    exact h
  · unfold restoInicial
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_div hf.ne' (pow_pos hp _).ne', Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hf.ne',
      Real.log_pow, add_zero]
    push_cast
    ring

end
end ReinasEnergia
