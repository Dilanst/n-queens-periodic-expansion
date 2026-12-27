import ReinasFisica

namespace ReinasEtiquetas.Momentos

noncomputable section
open MeasureTheory ReinasFisica.Gamma

variable {a b y : ℝ} {k : ℂ}

/-- Fase de la ventana fija en la variable y = k/t. -/
def fase (y : ℝ) := y⁻¹ + Real.log y - 1
def extremo (k : ℂ) (y : ℝ) := Complex.exp (-k * fase y)
def altura (k : ℂ) (y : ℝ) := Real.exp (-k.re * fase y)

theorem fasePos (hy : 0 < y) (h : y ≠ 1) : 0 < fase y := by
  have he := Real.log_lt_sub_one_of_pos (inv_pos.mpr hy) (inv_eq_one.not.mpr h)
  rw [Real.log_inv] at he
  unfold fase
  linarith

theorem derivFase (hy : 0 < y) : HasDerivAt fase ((y^2)⁻¹ * (y-1)) y := by
  convert (((hasDerivAt_id' y).inv hy.ne').add (Real.hasDerivAt_log hy.ne')).sub_const 1 using 1
  field_simp
  ring

theorem derivExtremo (k : ℂ) (hy : 0 < y) :
    HasDerivAt (extremo k) (-k * (nucleo k y * ((y:ℂ)-1))) y := by
  convert ((derivFase hy).ofReal_comp.const_mul (-k)).cexp using 1
  change -k * ((((y:ℂ)^2)⁻¹ * extremo k y) * ((y:ℂ)-1)) =
    extremo k y * (-k * (↑((y^2)⁻¹ * (y-1)) : ℂ))
  push_cast
  ring

theorem normaExtremo (k : ℂ) (y : ℝ) : ‖extremo k y‖ = altura k y := by
  simp [extremo, altura, Complex.norm_exp]

theorem norma (k : ℂ) (hy : 0 < y) : ‖nucleo k y‖ = (y^2)⁻¹ * altura k y := by
  change ‖((y:ℂ)^2)⁻¹ * extremo k y‖ = _
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
      normaExtremo]

theorem continua (k : ℂ) (hb : 0 < b) : ContinuousOn (nucleo k) (Set.Icc b a) := by
  intro y hy
  have hp := hb.trans_le hy.1
  have hc : ContinuousAt (fun x : ℝ => ((x:ℂ)^2)⁻¹) y := by
    exact (Complex.continuous_ofReal.continuousAt.pow 2).inv₀
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne'))
  exact (hc.mul (derivExtremo k hp).continuousAt).continuousWithinAt

theorem integrables (k : ℂ) (hb : 0 < b) :
    IntegrableOn (nucleo k) (Set.Icc b a) ∧
    IntegrableOn (fun y => nucleo k y * ((y:ℂ)-1)) (Set.Icc b a) ∧
    IntegrableOn (fun y => ‖nucleo k y‖ * (y-1)^2) (Set.Icc b a) := by
  have h := continua (a := a) k hb
  exact ⟨h.integrableOn_Icc, (h.mul (by fun_prop)).integrableOn_Icc,
    (h.norm.mul (by fun_prop)).integrableOn_Icc⟩

theorem extremos (k : ℂ) (hb : 0 < b) (hba : b ≤ a) :
    -k * (∫ y in Set.Icc b a, nucleo k y * ((y:ℂ)-1)) = extremo k a - extremo k b := by
  rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hba]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hba]
    exact fun _ hy => derivExtremo k (hb.trans_le hy.1)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (Integrable.const_mul (integrables k hb).2.1 (-k))

theorem firmado (hk : k ≠ 0) (hb : 0 < b) (hba : b ≤ a) :
    (∫ y in Set.Icc b a, nucleo k y * ((y:ℂ)-1)) = (extremo k b - extremo k a) / k := by
  apply (eq_div_iff hk).mpr
  rw [mul_comm]
  linear_combination -extremos k hb hba

/-- El primer momento conserva la cancelación de los dos extremos. -/
theorem primero (hk : 0 < k.re) (hb : 0 < b) (hba : b ≤ a) :
    m1 (Set.Icc b a) (nucleo k) ≤ 2 * Real.exp (-k.re * min (fase b) (fase a)) / ‖k‖ := by
  have hk' : k ≠ 0 := fun h => by simp [h] at hk
  rw [m1, firmado hk' hb hba, norm_div, two_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [normaExtremo, normaExtremo]
  exact add_le_add (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hk.le)))
    (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr hk.le)))

theorem derivAltura (k : ℂ) (hy : 0 < y) :
    HasDerivAt (altura k) (-k.re * (‖nucleo k y‖ * (y-1))) y := by
  convert ((derivFase hy).const_mul (-k.re)).exp using 1
  rw [norma k hy]
  unfold altura
  ring

theorem derivProducto (k : ℂ) (hy : 0 < y) :
    HasDerivAt (fun x => (x-1) * altura k x)
      (altura k y - k.re * (‖nucleo k y‖ * (y-1)^2)) y := by
  convert ((hasDerivAt_id' y).sub_const 1).mul (derivAltura k hy) using 1
  ring

theorem alturaIntegrable (k : ℂ) (hb : 0 < b) :
    IntegrableOn (altura k) (Set.Icc b a) := by
  apply ContinuousOn.integrableOn_Icc
  exact fun _ hy => (derivAltura k (hb.trans_le hy.1)).continuousAt.continuousWithinAt

theorem producto (k : ℂ) (hb : 0 < b) (hba : b ≤ a) :
    (∫ y in Set.Icc b a, altura k y) - k.re * m2 (Set.Icc b a) (nucleo k) =
      (a-1) * altura k a - (b-1) * altura k b := by
  have hi := (alturaIntegrable (a := a) k hb)
  have hj := Integrable.const_mul (integrables (a := a) k hb).2.2 k.re
  rw [m2, ← integral_const_mul, ← integral_sub hi hj, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hba]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (x-1) * altura k x)
  · rw [Set.uIcc_of_le hba]
    exact fun _ hy => derivProducto k (hb.trans_le hy.1)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (Integrable.sub hi hj)

/-- La derivada del producto conserva el signo favorable del borde y
controla el segundo momento absoluto sin aproximar la masa por una gaussiana. -/
theorem segundo (k : ℂ) (hb : 0 < b) (hb' : b ≤ 1) (ha : 1 ≤ a) :
    k.re * m2 (Set.Icc b a) (nucleo k) ≤ a^2 * m0 (Set.Icc b a) (nucleo k) := by
  have hm : k.re * m2 (Set.Icc b a) (nucleo k) ≤ (∫ y in Set.Icc b a, altura k y) := by
    apply sub_nonneg.mp
    rw [producto k hb (hb'.trans ha)]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb')
      (Real.exp_pos _).le).trans (mul_nonneg (sub_nonneg.mpr ha) (Real.exp_pos _).le))
  refine hm.trans ?_
  rw [m0, ← integral_const_mul]
  refine setIntegral_mono_on (alturaIntegrable k hb)
    (Integrable.const_mul (Integrable.norm (integrables k hb).1) (a^2)) measurableSet_Icc ?_
  intro y hy
  have hp := hb.trans_le hy.1
  calc
    altura k y = y^2 * ‖nucleo k y‖ := by
      rw [norma k hp, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ a^2 * ‖nucleo k y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hy.2 2) (norm_nonneg _)

theorem faseAcotada (hb : 0 < b) (hy : b ≤ y) :
    0 ≤ fase y ∧ fase y ≤ (y-1)^2 / b := by
  have hp := hb.trans_le hy
  constructor
  · by_cases h : y = 1
    · simp [fase, h]
    exact (fasePos hp h).le
  calc
    fase y ≤ y⁻¹ + (y-1) - 1 :=
      sub_le_sub_right (add_le_add_left (Real.log_le_sub_one_of_pos hp) _) _
    _ = (y-1)^2 / y := by field_simp; ring
    _ ≤ (y-1)^2 / b := div_le_div_of_nonneg_left (sq_nonneg _) hb hy

theorem cosInferior (x : ℝ) : 1 - |x| ≤ Real.cos x := by
  have h : |Real.sin (x/2)| * |Real.sin (x/2)| ≤ |x/2| * 1 :=
    mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
  rw [← sq, sq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [show Real.cos x = Real.cos (2 * (x / 2)) by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)],
      Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (x/2)]

theorem parteReal (k : ℂ) (hy : 0 < y) :
    (nucleo k y).re = ‖nucleo k y‖ * Real.cos (-k.im * fase y) := by
  rw [norma k hy]
  change (((y:ℂ)^2)⁻¹ * extremo k y).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [extremo, altura, Complex.exp_re, mul_assoc]

theorem punto (k : ℂ) (hb : 0 < b) (hy : b ≤ y) :
    ‖nucleo k y‖ - |k.im| / b * (‖nucleo k y‖ * (y-1)^2) ≤ (nucleo k y).re := by
  obtain ⟨hn, hp⟩ := faseAcotada hb hy
  rw [parteReal k (hb.trans_le hy)]
  have hc := cosInferior (-k.im * fase y)
  rw [abs_mul, abs_neg, abs_of_nonneg hn] at hc
  have he := mul_le_mul_of_nonneg_left hp (abs_nonneg k.im)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left he 1).trans hc) (norm_nonneg _))
  exact le_of_eq (by ring)

theorem oscilacion (k : ℂ) (hb : 0 < b) :
    m0 (Set.Icc b a) (nucleo k) - |k.im| / b * m2 (Set.Icc b a) (nucleo k) ≤
      ‖∫ y in Set.Icc b a, nucleo k y‖ := by
  obtain ⟨h, _, h₂⟩ := integrables (a := a) k hb
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [m0, m2, ← integral_const_mul, ← integral_sub (Integrable.norm h)
    (Integrable.const_mul h₂ (|k.im| / b))]
  refine le_trans ?_ (integral_re h).le
  exact setIntegral_mono_on (Integrable.sub (Integrable.norm h)
    (Integrable.const_mul h₂ (|k.im| / b))) (Integrable.re h)
    measurableSet_Icc (fun _ hy => punto k hb hy.1)

theorem sector (hb : 0 < b) (hb' : b ≤ 1) (ha : 1 ≤ a)
    (hs : 2 * (|k.im| / b) * a^2 ≤ k.re) :
    m0 (Set.Icc b a) (nucleo k) ≤ 2 * ‖∫ y in Set.Icc b a, nucleo k y‖ := by
  have hs' : 0 ≤ m2 (Set.Icc b a) (nucleo k) :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have h := (mul_le_mul_of_nonneg_right hs hs').trans (segundo k hb hb' ha)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have he : 2 * (|k.im| / b) * m2 (Set.Icc b a) (nucleo k) ≤ m0 (Set.Icc b a) (nucleo k) := by
    apply le_of_mul_le_mul_left _ (pow_pos ha' 2)
    linarith only [h]
  linarith only [he, oscilacion (a := a) k hb]

/-- El aumento desde b hasta el punto crítico controla la altura del peor
extremo. La desigualdad exponencial evita imponer un umbral para Re k. -/
theorem aumento (hk : 0 < k.re) (hb : 0 < b) (hb' : b ≤ 1) (ha : 1 ≤ a) :
    1 - altura k b ≤ k.re * m0 (Set.Icc b a) (nucleo k) := by
  have hi := integrables (a := 1) k hb
  have hd : IntegrableOn (fun y => -k.re * (‖nucleo k y‖ * (y-1))) (Set.Icc b 1) :=
    Integrable.const_mul (((continua (a := 1) k hb).norm.mul (by fun_prop :
      ContinuousOn (fun y : ℝ => y-1) (Set.Icc b 1))).integrableOn_Icc) _
  have he : (∫ y in Set.Icc b 1, -k.re * (‖nucleo k y‖ * (y-1))) = altura k 1 - altura k b := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb']
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [Set.uIcc_of_le hb']
      exact fun _ hy => derivAltura k (hb.trans_le hy.1)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb').mpr hd
  rw [show altura k 1 = 1 by simp [altura, fase]] at he
  rw [← he, m0, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set
    (Integrable.const_mul (Integrable.norm (integrables (a := a) k hb).1) k.re)
    (ae_of_all _ (fun y => mul_nonneg hk.le (norm_nonneg _)))
    (Set.Icc_subset_Icc le_rfl ha).eventuallyLE)
  refine setIntegral_mono_on hd (Integrable.const_mul (Integrable.norm hi.1) k.re)
    measurableSet_Icc ?_
  intro y hy
  linarith only [mul_nonneg (mul_nonneg hk.le (norm_nonneg (nucleo k y))) (hb.trans_le hy.1).le]

theorem dominaDesde {d : ℝ} (hk : 0 < k.re) (hb : 0 < b) (hb' : b ≤ 1) (ha : 1 ≤ a)
    (hd : d ≤ fase b) : d * Real.exp (-k.re * d) ≤
      m0 (Set.Icc b a) (nucleo k) := by
  have he : altura k b ≤ Real.exp (-k.re * d) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hk.le))
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k.re * d)) (Real.exp_pos (-k.re * d)).le
  rw [← Real.exp_add, show k.re * d + -k.re * d = 0 by ring, Real.exp_zero] at hm
  apply le_of_mul_le_mul_left _ hk
  linarith only [he, hm, aumento hk hb hb' ha]

theorem domina (hk : 0 < k.re) (hb : 0 < b) (hb' : b ≤ 1) (ha : 1 ≤ a) :
    min (fase b) (fase a) * Real.exp (-k.re * min (fase b) (fase a)) ≤
      m0 (Set.Icc b a) (nucleo k) :=
  dominaDesde hk hb hb' ha (min_le_left _ _)

/-- Un radio relativo que sólo depende de los extremos de la ventana
basta simultáneamente para la cota real y para limitar la oscilación. -/
theorem desdeDisco {a b s δ : ℝ} {k : ℂ} (hb : 0 < b) (hs : 0 < s)
    (hd : δ ≤ 1/2) (ha : 4 * δ * a^2 ≤ b) (hk : ‖k - (s:ℂ)‖ ≤ δ * s) :
    s / 2 ≤ k.re ∧ 2 * (|k.im| / b) * a^2 ≤ k.re := by
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hk)).1
  have h₂ := (Complex.abs_im_le_norm _).trans hk
  simp only [Complex.sub_re, Complex.ofReal_re] at h₁
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h₂
  have hr : s / 2 ≤ k.re := by linarith only [h₁, mul_le_mul_of_nonneg_right hd hs.le]
  refine ⟨hr, le_trans ?_ hr⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ hb).mpr
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),
    mul_le_mul_of_nonneg_right ha hs.le]

def constante (b a : ℝ) := max (8 / min (fase b) (fase a)) (4 * a^2)

theorem minimoPos (hb : 0 < b) (hb' : b < 1) (ha : 1 < a) :
    0 < min (fase b) (fase a) :=
  lt_min (fasePos hb hb'.ne) (fasePos (zero_lt_one.trans ha) ha.ne')

theorem constantePos (hb : 0 < b) (hb' : b < 1) (ha : 1 < a) : 0 < constante b a :=
  lt_of_lt_of_le (div_pos (by norm_num) (minimoPos hb hb' ha)) (le_max_left _ _)

theorem normalizados {s : ℝ} (hb : 0 < b) (hb' : b < 1) (ha : 1 < a) (hs : 0 < s)
    (hr : s / 2 ≤ k.re) (hsec : 2 * (|k.im| / b) * a^2 ≤ k.re) :
    (∫ y in Set.Icc b a, nucleo k y) ≠ 0 ∧
    m0 (Set.Icc b a) (nucleo k) ≤ 2 * ‖∫ y in Set.Icc b a, nucleo k y‖ ∧
    m1 (Set.Icc b a) (nucleo k) ≤ constante b a / s * ‖∫ y in Set.Icc b a, nucleo k y‖ ∧
    m2 (Set.Icc b a) (nucleo k) ≤ constante b a / s * ‖∫ y in Set.Icc b a, nucleo k y‖ := by
  have hk : 0 < k.re := (half_pos hs).trans_le hr
  have hd := minimoPos hb hb' ha
  have h₀ := sector hb hb'.le ha.le hsec
  have hm := (domina hk hb hb'.le ha.le).trans h₀
  have hj : (∫ y in Set.Icc b a, nucleo k y) ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hm
    exact (not_le_of_gt (mul_pos hd (Real.exp_pos _))) hm
  refine ⟨hj, h₀, ?_, ?_⟩
  · refine (primero hk hb (hb'.trans ha).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hs.le) (norm_nonneg _))
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (half_pos hs)
      (hr.trans (Complex.re_le_norm _)))
    rw [div_mul_eq_mul_div, div_div_eq_mul_div, div_le_div_iff_of_pos_right hs,
      div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).mpr (by linarith only [hm])
  · have h₂ : 0 ≤ m2 (Set.Icc b a) (nucleo k) :=
      integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have h := ((mul_le_mul_of_nonneg_right hr h₂).trans (segundo k hb hb'.le ha.le)).trans
      (mul_le_mul_of_nonneg_left h₀ (sq_nonneg a))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hs.le) (norm_nonneg _))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs).mpr (by linarith only [h])

/-- El momento primero normalizado también conserva un factor exponencial.
Sólo se emplea la mitad del exponente para dominar la masa. -/
theorem exponencial (hb : 0 < b) (hb' : b < 1) (ha : 1 < a) (hk : 0 < k.re)
    (hsec : 2 * (|k.im| / b) * a^2 ≤ k.re) :
    m1 (Set.Icc b a) (nucleo k) ≤
      8 / (min (fase b) (fase a) * k.re) * Real.exp (-k.re * (min (fase b) (fase a) / 2)) *
      ‖∫ y in Set.Icc b a, nucleo k y‖ := by
  let d := min (fase b) (fase a)
  have hd : 0 < d := minimoPos hb hb' ha
  have h₀ := sector hb hb'.le ha.le hsec
  have hm := (dominaDesde hk hb hb'.le ha.le
    ((half_le_self hd.le).trans (min_le_left (fase b) (fase a)))).trans h₀
  refine (primero hk hb (hb'.trans ha).le).trans ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hk (Complex.re_le_norm _)) ?_
  have he : Real.exp (-k.re * d) = Real.exp (-k.re * (d/2)) * Real.exp (-k.re * (d/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change 2 * Real.exp (-k.re * d) / k.re ≤
    8 / (d * k.re) * Real.exp (-k.re * (d/2)) * ‖∫ y in Set.Icc b a, nucleo k y‖
  rw [he]
  have ht := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-k.re * (d/2))).le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← div_div,
    div_le_div_iff_of_pos_right hk, le_div_iff₀ hd]
  linarith only [ht]

end
end ReinasEtiquetas.Momentos
