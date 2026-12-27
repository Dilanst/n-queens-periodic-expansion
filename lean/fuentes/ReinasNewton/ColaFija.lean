import ReinasNewton.SerieMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem colaPequena {r s t : ℝ} (hr : r ≤ 1) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    |colaExp s - colaExp t| ≤ Real.exp 1 * r * |s-t| := by
  have rango (z : ℝ) (h : |z| ≤ r) :
      Real.exp z ∈ Set.Icc (1-Real.exp 1*r) (1+Real.exp 1*r) := by
    have amp (a : ℝ) (ha : |a| ≤ 1) :
        Real.exp a ∈ Set.Icc (Real.exp (-1)) (Real.exp 1) :=
      ⟨Real.exp_le_exp.mpr (abs_le.mp ha).1,Real.exp_le_exp.mpr (abs_le.mp ha).2⟩
    have hw := anchoExp (Real.exp_pos _) (Real.exp_pos _) (amp z (h.trans hr))
      (amp 0 (by norm_num)) (show |z-0| ≤ r by rwa [sub_zero])
    rw [Real.exp_zero] at hw
    constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2]
  obtain ⟨a,hl,hu,he⟩ := pendienteExp (rango s hs) (rango t ht)
  have ha : |a-1| ≤ Real.exp 1*r := abs_le.mpr (by constructor <;> linarith only [hl,hu])
  rw [show colaExp s - colaExp t = (a-1)*(s-t) by unfold colaExp; linarith only [he],abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- Dos potencias adicionales en cada aplicación de la misma inversa.
El parámetro A controla el desplazamiento físico. C mide el error anterior. -/
theorem siguienteCola (r : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ (B : ℝ) (m : ℕ), 0 ≤ B ∧ ∀ n : ℕ, m ≤ n → 0 < n → ∀ u v : ℝ,
      |u| ≤ A / (n:ℝ)^2 → |u-v| ≤ C / (n:ℝ)^(2*(r+1)) →
      |colaExp u - (taylorExp (r+1) v - 1 - v)| ≤ B / (n:ℝ)^(2*(r+1+1)) := by
  let T := ((r+2).succ:ℝ) / (((r+2).factorial:ℝ)*((r+2:ℕ):ℝ))
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (A+C)
  refine ⟨Real.exp 1*(A+C)*C + (A+C)^(r+2)*T,m,by positivity,?_⟩
  intro n hn hp u v hu hv
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have h : (A+C)/(n:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (hm.le.trans ((show (m:ℝ) ≤ n by exact_mod_cast hn).trans (by nlinarith only [h1])))
  have hu' := hu.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  have hv' : |v| ≤ (A+C)/(n:ℝ)^2 := by
    rw [add_div,add_comm]
    have h' : C/(n:ℝ)^(2*(r+1)) ≤ C/(n:ℝ)^2 :=
      div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 (by omega))
    rw [abs_sub_comm] at hv
    simpa only [sub_zero] using (abs_sub_le v u 0).trans
      (add_le_add (hv.trans h') (show |u-0| ≤ A/(n:ℝ)^2 by rwa [sub_zero]))
  have h₁ := (colaPequena h hu' hv').trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₂ : |Real.exp v - taylorExp (r+1) v| ≤ |v|^(r+2)*T :=
    Real.exp_bound (hv'.trans h) (Nat.succ_pos (r+1))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv' (r+2)) hT)
  rw [show colaExp u - (taylorExp (r+1) v - 1 - v) =
    (colaExp u - colaExp v) + (Real.exp v - taylorExp (r+1) v) by unfold colaExp;ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
  rw [← mul_div_assoc (Real.exp 1) (A+C),div_mul_div_comm,← pow_add,div_pow,← pow_mul (n:ℝ),
    div_mul_eq_mul_div,add_div,show 2+2*(r+1)=2*(r+1+1) by omega]

end
end ReinasNewton
