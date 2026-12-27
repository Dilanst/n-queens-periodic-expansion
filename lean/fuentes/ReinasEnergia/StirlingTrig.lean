import ReinasEnergia.StirlingPiMeta

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


open Complex in
theorem diferenciasCirculo (x y : ℝ) (h : |y-x| ≤ 1) :
    |Real.cos y - Real.cos x - (-Real.sin x)*(y-x)| ≤ |y-x|^2 ∧
    |Real.sin y - Real.sin x - Real.cos x*(y-x)| ≤ |y-x|^2 := by
  let z : ℂ := ((y-x:ℝ):ℂ)*I
  have hz : ‖z‖ = |y-x| := by
    have h0 (t : ℝ) : ‖(t:ℂ)*I‖ = |t| := by simp [norm_mul, Real.norm_eq_abs]
    exact h0 _
  have he : exp (x*I) * (exp z - 1 - z) =
      exp (y*I) - exp (x*I) - (exp (x*I)*I)*((y-x:ℝ):ℂ) := by
    rw [mul_sub, mul_sub, mul_one, ← exp_add]
    have hh : (x:ℂ)*I + z = y*I := by unfold z; push_cast; ring
    rw [hh]
    unfold z
    ring
  have hn := mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by rwa [hz]))
    (norm_nonneg (exp (x*I)))
  rw [← norm_mul, he, norm_exp_ofReal_mul_I, one_mul, hz] at hn
  constructor
  · simpa only [sub_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, zero_sub] using (abs_re_le_norm _).trans hn
  · simpa only [sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, add_zero, zero_add] using (abs_im_le_norm _).trans hn

def angulo := Real.pi / 2
def sen (t : ℝ) := Real.sin (angulo * t)
def coseno (t : ℝ) := Real.cos (angulo * t)

theorem anguloPos : 0 < angulo := half_pos Real.pi_pos

theorem derivaSeno : Deriva 0 1 sen (fun t => angulo * coseno t) := by
  intro t _
  have h : Pend 0 angulo Real.sin (angulo*t+0) (Real.cos (angulo*t+0)) := by
    intro ε he
    refine ⟨min 1 ε, lt_min one_pos he,?_⟩
    intro y _ hy
    have hm := le_min_iff.mp hy
    exact (diferenciasCirculo _ _ hm.1).2.trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hm.2 (abs_nonneg _))
  have hf : ∀ y ∈ Icc (0:ℝ) 1, angulo*y+0 ∈ Icc (0:ℝ) angulo := by
    intro y hy
    rw [add_zero]
    exact ⟨mul_nonneg anguloPos.le hy.1,mul_le_of_le_one_right anguloPos.le hy.2⟩
  simpa only [add_zero,sen,coseno] using afin hf h

theorem derivaCoseno : Deriva 0 1 coseno (fun t => angulo * (-sen t)) := by
  intro t _
  have h : Pend 0 angulo Real.cos (angulo*t+0) (-Real.sin (angulo*t+0)) := by
    intro ε he
    refine ⟨min 1 ε, lt_min one_pos he,?_⟩
    intro y _ hy
    have hm := le_min_iff.mp hy
    exact (diferenciasCirculo _ _ hm.1).1.trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hm.2 (abs_nonneg _))
  have hf : ∀ y ∈ Icc (0:ℝ) 1, angulo*y+0 ∈ Icc (0:ℝ) angulo := by
    intro y hy
    rw [add_zero]
    exact ⟨mul_nonneg anguloPos.le hy.1,mul_le_of_le_one_right anguloPos.le hy.2⟩
  simpa only [add_zero,sen,coseno] using afin hf h

theorem derivaSenoPotencia (j : ℕ) : Deriva 0 1 (fun t => (sen t)^(j+1))
    (fun t => ((j:ℝ)+1)*angulo*coseno t*(sen t)^j) := by
  induction j with
  | zero => simpa using derivaSeno
  | succ j ih =>
    intro t ht
    have h := producto (ih t ht) (derivaSeno t ht)
    dsimp only at h ⊢
    simp only [pow_succ] at h ⊢
    convert h using 1
    push_cast
    ring

theorem pasoWallis {j : ℕ} {a : ℝ}
    (hi : Integral (fun t => angulo*(sen t)^j) a) :
    Integral (fun t => angulo*(sen t)^(j+2)) (a*((j:ℝ)+1)/((j:ℝ)+2)) := by
  obtain ⟨F,hF,rfl⟩ := hi
  refine ⟨fun t => 1/((j:ℝ)+2)*(((j:ℝ)+1)*F t - coseno t*(sen t)^(j+1)),?_,?_⟩
  · intro t ht
    have h := (((hF t ht).por producto ((j:ℝ)+1)).resta
      (producto (derivaCoseno t ht) (derivaSenoPotencia j t ht))).por producto (1/((j:ℝ)+2))
    have hh : coseno t ^ 2 = 1 - sen t ^ 2 :=
      eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (angulo*t))
    dsimp only at h ⊢
    convert h using 1
    field_simp
    rw [pow_succ _ (j+1), pow_succ (sen t) j]
    linear_combination ((j:ℝ)+1)*angulo*(sen t)^j * hh
  · have hc : coseno 1 = 0 := by simp [coseno,angulo]
    have hs : sen 0 = 0 := by simp [sen]
    dsimp only
    rw [hs,hc,zero_pow (by omega : j+1 ≠ 0)]
    ring

def valorWallis : ℕ → ℝ
  | 0 => angulo
  | 1 => 1
  | j+2 => valorWallis j * ((j:ℝ)+1)/((j:ℝ)+2)

theorem integralWallis (j : ℕ) :
    Integral (fun t => angulo*(sen t)^j) (valorWallis j) := by
  match j with
  | 0 => simpa [valorWallis] using intConstante angulo
  | 1 =>
    refine ⟨fun t => -1 * coseno t, ?_,?_⟩
    · simpa only [pow_one,neg_mul,one_mul,mul_neg,neg_neg] using derivaCoseno.por producto (-1)
    · simp [valorWallis,coseno,angulo]
  | j+2 => exact pasoWallis (integralWallis j)

end
end ReinasEnergia
