import ReinasMomentos.DiscoComplejoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}


theorem colaLipschitz {u v : ℂ} {k : ℝ} (hk : 2*k ≤ 1) (hu : ‖u‖ ≤ k) (hv : ‖v‖ ≤ k) :
    ‖colaC u - colaC v‖ ≤ 6*k*‖u-v‖ := by
  have hd : ‖u-v‖ ≤ 2*k := (norm_sub_le _ _).trans (by linarith only [hu,hv])
  have h := Complex.norm_exp_sub_one_le (hd.trans hk)
  have h₁ := Complex.norm_exp_sub_one_le (hv.trans (by linarith only [hk]))
  have h₂ := Complex.norm_exp_sub_one_sub_id_le (hd.trans hk)
  have e : colaC u - colaC v =
      (Complex.exp v - 1) * (Complex.exp (u-v) - 1) + (Complex.exp (u-v) - 1 - (u-v)) := by
    unfold colaC
    rw [show Complex.exp u = Complex.exp v * Complex.exp (u-v) by
      rw [← Complex.exp_add, add_sub_cancel]]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h₃ := mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) h
    (norm_nonneg _) (by linarith only [norm_nonneg v,hv])
  have h₄ := mul_le_mul_of_nonneg_right hd (norm_nonneg (u-v))
  linarith only [h₂,h₃,h₄]

theorem cuboPotencia {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖x^3-y^3‖ ≤ 12*‖x-y‖ := by
  rw [show x^3-y^3 = (x*x+x*y+y*y)*(x-y) by ring,norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  refine (add_le_add (norm_add_le (x*x) (x*y)) (le_refl ‖y*y‖)).trans ?_
  rw [norm_mul,norm_mul,norm_mul]
  linarith only [mul_le_mul hx hx (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul hx hy (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul hy hy (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem cuboLipschitz {a x y : ℂ} {k : ℝ} (hk : 2*k ≤ 1) (ha : ‖a‖ ≤ k)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : ‖cuboC a x - cuboC a y‖ ≤ 48*k*‖x-y‖ := by
  have h (s : ℂ) (hs : ‖s‖ ≤ 2) : ‖1-a*s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    linarith only [hk,mul_le_mul ha hs (norm_nonneg _) ((norm_nonneg a).trans ha)]
  have e : cuboC a x - cuboC a y =
      (x-y)*(1^3-(1-a*x)^3) + y*((1-a*y)^3-(1-a*x)^3) := by unfold cuboC; ring
  have h₁ := cuboPotencia (by simp : ‖(1:ℂ)‖ ≤ 2) (h x hx)
  have h₂ := cuboPotencia (h y hy) (h x hx)
  rw [sub_sub_cancel,norm_mul] at h₁
  rw [show (1:ℂ)-a*y-(1-a*x)=a*(x-y) by ring,norm_mul] at h₂
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg a).trans ha)) (by norm_num))) (norm_nonneg (x-y))
  have h₄ := mul_le_mul hy (h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (by norm_num))) (norm_nonneg _) (by norm_num)
  linarith only [h₃,h₄]

theorem parteLocalC {a u v r s : ℂ} {k d : ℝ} (hk : 2*k ≤ 1) (ha : ‖a‖ ≤ k/2)
    (hu : ‖u‖ ≤ k) (hv : ‖v‖ ≤ k) (hr : ‖r‖ ≤ k) (hs : ‖s‖ ≤ k)
    (huv : ‖u-v‖ ≤ d) (hrs : ‖r-s‖ ≤ d) :
    ‖(colaC u + cuboC a (1+r)) - (colaC v + cuboC a (1+s))‖ ≤ 30*k*d := by
  have h (x : ℂ) (hx : ‖x‖ ≤ k) : ‖1+x‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one];linarith only [hx,hk])
  have h₁ := colaLipschitz hk hu hv
  have h₂ := cuboLipschitz (by linarith only [hk] : 2*(k/2) ≤ 1) ha (h r hr) (h s hs)
  rw [add_sub_add_left_eq_sub] at h₂
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left huv ((norm_nonneg u).trans hu),
    mul_le_mul_of_nonneg_left hrs ((norm_nonneg u).trans hu)]


end
end ReinasMomentos
