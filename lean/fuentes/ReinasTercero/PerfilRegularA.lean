import ReinasTercero.TerceroMeta

/-! # Funciones con dos diferencias O(|s t|), y el lema de las dos diferencias para integrales. Demostrado.

`pr_Dos a b C f`: f está acotada, es lipschitziana y sus segundas diferencias en [a, b] son O(|s t|), todo con
la constante C. Se conserva por sumas, productos e inversos. `pr_extremo` es el lema de las dos diferencias: la
integral de un producto de tres factores lipschitzianos hasta un extremo afín está en la clase. No usa
derivadas: la diferencia que cae en un factor se deja quieta moviendo también la variable de integración. -/
namespace ReinasTercero
open Set Finset ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

/-! ## 1. La clase -/

/-- Acotada, lipschitziana y con segundas diferencias O(|s t|) en [a, b], con una misma constante. -/
structure pr_Dos {E : Type} [NormedAddCommGroup E] (a b C : ℝ) (f : ℝ → E) : Prop where
  pos : 0 ≤ C
  cota : ∀ x ∈ Icc a b, ‖f x‖ ≤ C
  lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f y - f x‖ ≤ C*|y-x|
  dos : ∀ x s t, x ∈ Icc a b → x+s ∈ Icc a b → x+t ∈ Icc a b → x+s+t ∈ Icc a b →
    ‖f (x+s+t) - f (x+s) - (f (x+t) - f x)‖ ≤ C*(|s| * |t|)

variable {a b C C₁ C₂ : ℝ} {f g : ℝ → ℝ}

theorem pr_Dos.sube (h : pr_Dos a b C₁ f) (hC : C₁ ≤ C₂) : pr_Dos a b C₂ f where
  pos := h.pos.trans hC
  cota x hx := (h.cota x hx).trans hC
  lip x hx y hy := (h.lip x hx y hy).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  dos x s t h0 h1 h2 h3 := (h.dos x s t h0 h1 h2 h3).trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem pr_Dos.igual (h : pr_Dos a b C f) (he : ∀ x ∈ Icc a b, g x = f x) : pr_Dos a b C g where
  pos := h.pos
  cota x hx := by rw [he x hx]; exact h.cota x hx
  lip x hx y hy := by rw [he x hx,he y hy]; exact h.lip x hx y hy
  dos x s t h0 h1 h2 h3 := by rw [he _ h0,he _ h1,he _ h2,he _ h3]; exact h.dos x s t h0 h1 h2 h3

theorem pr_Dos.cte {c : ℝ} (hc : |c| ≤ C) : pr_Dos a b C fun _ => c where
  pos := (abs_nonneg c).trans hc
  cota _ _ := hc
  lip x _ y _ := by
    rw [sub_self,norm_zero]; exact mul_nonneg ((abs_nonneg c).trans hc) (abs_nonneg _)
  dos x s t _ _ _ _ := by
    simp only [sub_self,norm_zero]; exact mul_nonneg ((abs_nonneg c).trans hc) (by positivity)

theorem pr_Dos.mas (hf : pr_Dos a b C₁ f) (hg : pr_Dos a b C₂ g) : pr_Dos a b (C₁+C₂) fun x => f x + g x where
  pos := add_nonneg hf.pos hg.pos
  cota x hx := (norm_add_le _ _).trans (add_le_add (hf.cota x hx) (hg.cota x hx))
  lip x hx y hy := by
    rw [show f y + g y - (f x + g x) = (f y - f x) + (g y - g x) by ring,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.lip x hx y hy) (hg.lip x hx y hy))
  dos x s t h0 h1 h2 h3 := by
    rw [show f (x+s+t) + g (x+s+t) - (f (x+s) + g (x+s)) - (f (x+t) + g (x+t) - (f x + g x)) =
      (f (x+s+t) - f (x+s) - (f (x+t) - f x)) + (g (x+s+t) - g (x+s) - (g (x+t) - g x)) by ring,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.dos x s t h0 h1 h2 h3) (hg.dos x s t h0 h1 h2 h3))

/-- Cota de un producto a partir de las de sus factores. -/
theorem pr_por {u v p q : ℝ} (hu : |u| ≤ p) (hv : |v| ≤ q) : |u*v| ≤ p*q := by
  rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem pr_Dos.por (hf : pr_Dos a b C₁ f) (hg : pr_Dos a b C₂ g) :
    pr_Dos a b (4*(C₁*C₂)) fun x => f x * g x := by
  have h0 : 0 ≤ C₁*C₂ := mul_nonneg hf.pos hg.pos
  refine ⟨by positivity,fun x hx => ?_,fun x hx y hy => ?_,fun x s t h0' h1 h2 h3 => ?_⟩
  · exact (pr_por (hf.cota x hx) (hg.cota x hx)).trans (by linarith)
  · rw [show f y * g y - f x * g x = (f y - f x) * g y + f x * (g y - g x) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (pr_por (hf.lip x hx y hy) (hg.cota y hy))
      (pr_por (hf.cota x hx) (hg.lip x hx y hy))).trans ?_)
    have : 0 ≤ C₁*C₂*|y-x| := by positivity
    linarith
  · have e1 : |x+s+t-(x+s)| = |t| := by rw [show x+s+t-(x+s) = t by ring]
    have e2 : |x+s+t-(x+t)| = |s| := by rw [show x+s+t-(x+t) = s by ring]
    have e3 : |x+s-x| = |s| := by rw [show x+s-x = s by ring]
    have e4 : |x+t-x| = |t| := by rw [show x+t-x = t by ring]
    have k1 := pr_por (hf.dos x s t h0' h1 h2 h3) (hg.cota _ h3)
    have k2 := pr_por (hf.cota _ h0') (hg.dos x s t h0' h1 h2 h3)
    have k3 := pr_por (hf.lip x h0' (x+s) h1) (hg.lip (x+s) h1 (x+s+t) h3)
    have k4 := pr_por (hf.lip x h0' (x+t) h2) (hg.lip (x+t) h2 (x+s+t) h3)
    rw [e3,e1] at k3
    rw [e4,e2] at k4
    rw [show f (x+s+t) * g (x+s+t) - f (x+s) * g (x+s) - (f (x+t) * g (x+t) - f x * g x) =
      (f (x+s+t) - f (x+s) - (f (x+t) - f x)) * g (x+s+t) + f x * (g (x+s+t) - g (x+s) - (g (x+t) - g x)) +
      (f (x+s) - f x) * (g (x+s+t) - g (x+s)) + (f (x+t) - f x) * (g (x+s+t) - g (x+t)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add k1 k2)) k3)) k4).trans (le_of_eq ?_))
    ring

theorem pr_Dos.escala (hf : pr_Dos a b C f) {c D : ℝ} (hc : |c| ≤ D) : pr_Dos a b (D*C) fun x => c * f x := by
  have hD : 0 ≤ D := (abs_nonneg c).trans hc
  refine ⟨mul_nonneg hD hf.pos,fun x hx => pr_por hc (hf.cota x hx),fun x hx y hy => ?_,
    fun x s t h0 h1 h2 h3 => ?_⟩
  · rw [← mul_sub,mul_assoc]; exact pr_por hc (hf.lip x hx y hy)
  · rw [← mul_sub,← mul_sub,← mul_sub,mul_assoc]; exact pr_por hc (hf.dos x s t h0 h1 h2 h3)

theorem pr_Dos.total {ι : Type} (S : Finset ι) {F : ι → ℝ → ℝ} {D : ι → ℝ}
    (h : ∀ j ∈ S, pr_Dos a b (D j) (F j)) : pr_Dos a b (∑ j ∈ S, D j) fun x => ∑ j ∈ S, F j x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pr_Dos.cte (a := a) (b := b) (c := 0) (C := 0) (by simp)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (mem_insert_self j S)).mas (ih fun i hi => h i (mem_insert_of_mem hi))

/-- El inverso de una función positiva, si está acotado por B. -/
theorem pr_Dos.inverso (hf : pr_Dos a b C f) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ Icc a b, 0 < f x ∧ (f x)⁻¹ ≤ B) :
    pr_Dos a b (B + B^2*C + 2*(B^3*C^2)) fun x => (f x)⁻¹ := by
  have hC := hf.pos
  have p1 : 0 ≤ B^2*C := by positivity
  have p2 : 0 ≤ B^3*C^2 := by positivity
  have ab (x : ℝ) (hx : x ∈ Icc a b) : |(f x)⁻¹| ≤ B := by
    rw [abs_of_pos (inv_pos.mpr (h x hx).1)]; exact (h x hx).2
  have id2 (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (f y)⁻¹ - (f x)⁻¹ = -(f y - f x) * ((f x)⁻¹*(f y)⁻¹) := by
    rw [inv_sub_inv (h y hy).1.ne' (h x hx).1.ne',div_eq_mul_inv,mul_inv]; ring
  have lip (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |(f y)⁻¹ - (f x)⁻¹| ≤ C*|y-x| * (B*B) := by
    rw [id2 x y hx hy]
    refine pr_por ?_ (pr_por (ab x hx) (ab y hy))
    rw [abs_neg]; exact hf.lip x hx y hy
  refine ⟨by positivity,fun x hx => (ab x hx).trans (by linarith),fun x hx y hy => ?_,
    fun x s t h0 h1 h2 h3 => ?_⟩
  · refine (lip x y hx hy).trans ?_
    calc C*|y-x| * (B*B) = B^2*C*|y-x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have e2 : |x+s+t-(x+t)| = |s| := by rw [show x+s+t-(x+t) = s by ring]
    have e3 : |x+s-x| = |s| := by rw [show x+s-x = s by ring]
    have e4 : |x+t-x| = |t| := by rw [show x+t-x = t by ring]
    have k1 := pr_por (hf.dos x s t h0 h1 h2 h3) (pr_por (ab _ h1) (ab _ h3))
    have k2 := hf.lip x h0 (x+t) h2
    have k3 := pr_por (ab _ h3) (lip x (x+s) h0 h1)
    have k4 := pr_por (ab _ h0) (lip (x+t) (x+s+t) h2 h3)
    rw [e4] at k2
    rw [e3] at k3
    rw [e2] at k4
    have k5 := pr_por k2 ((abs_add_le _ _).trans (add_le_add k3 k4))
    have e : (f (x+s+t))⁻¹ - (f (x+s))⁻¹ - ((f (x+t))⁻¹ - (f x)⁻¹) =
        -((f (x+s+t) - f (x+s) - (f (x+t) - f x)) * ((f (x+s))⁻¹*(f (x+s+t))⁻¹)) +
        -((f (x+t) - f x) * ((f (x+s+t))⁻¹*((f (x+s))⁻¹ - (f x)⁻¹) +
          (f x)⁻¹*((f (x+s+t))⁻¹ - (f (x+t))⁻¹))) := by
      rw [id2 (x+s) (x+s+t) h1 h3,id2 x (x+t) h0 h2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_neg]
    refine (add_le_add k1 k5).trans ?_
    calc _ = (B^2*C + 2*(B^3*C^2))*(|s| * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ## 2. Integrales hasta un extremo afín -/

/-- Argumento de un factor: lipschitziano, y quieto al mover las dos variables en una dirección. -/
def pr_Rumbo (A : Peso) : Prop :=
  (∀ x y s t, |A (x+s) (y+t) - A x y| ≤ |s| + 2*|t|) ∧
    ∃ κ : ℝ, |κ| ≤ 1 ∧ ∀ x y t, A (x+t) (y+κ*t) = A x y

/-- Factor acotado y lipschitziano en las dos variables. -/
def pr_Buena (B : ℝ) (P : Peso) : Prop :=
  (∀ x y, |P x y| ≤ B) ∧ ∀ x y s t, |P (x+s) (y+t) - P x y| ≤ B*(|s| + 2*|t|)

variable {B : ℝ}

theorem pr_Rumbo.buena {A : Peso} (hA : pr_Rumbo A) (hf : Entera B f) (r : ℝ) :
    pr_Buena B fun x y => f (A (x+r) y) := by
  refine ⟨fun x y => hf.2.1 _,fun x y s t => (hf.2.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hf.1)⟩
  rw [show x+s+r = x+r+s by ring]
  exact hA.1 (x+r) y s t

theorem pr_Buena.continua {P : Peso} (hP : pr_Buena B P) (x : ℝ) : Continuous (P x) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hP.1 0 0)
  refine (LipschitzWith.of_dist_le_mul (K := (2*B).toNNReal) fun y z => ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,Real.dist_eq]
  have h := hP.2 x z 0 (y-z)
  rw [add_zero,add_sub_cancel,abs_zero,zero_add] at h
  linarith

/-- La integral de un factor acotado. -/
theorem pr_cota {F : ℝ → ℝ} {m : ℝ} (h : ∀ y, |F y| ≤ m) (u v : ℝ) : |∫ y in u..v, F y| ≤ m*|v-u| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := F) fun y _ => h y

/-- Una integral hasta un extremo afín se mueve poco si su integrando es pequeño y se mueve poco en alguna
dirección (1, κ). -/
theorem pr_corre {D : Peso} {m₀ m₁ κ m w x t : ℝ} (hc : ∀ x, Continuous (D x)) (h0 : ∀ x y, |D x y| ≤ m₀)
    (hκ : |κ| ≤ 1) (hm : |m| ≤ 1) (hw : |w| ≤ 1) (h1 : ∀ y, |D (x+t) (y+κ*t) - D x y| ≤ m₁) :
    |(∫ y in (0:ℝ)..(w+m*t), D (x+t) y) - ∫ y in (0:ℝ)..w, D x y| ≤ m₁ + 3*(|t| * m₀) := by
  have hm0 : 0 ≤ m₀ := (abs_nonneg _).trans (h0 0 0)
  have hm1 : 0 ≤ m₁ := (abs_nonneg _).trans (h1 0)
  have hcg : Continuous fun y => D (x+t) (y+κ*t) := (hc (x+t)).comp (continuous_add_right _)
  have ig (u v : ℝ) : IntervalIntegrable (fun y => D (x+t) (y+κ*t)) volume u v := hcg.intervalIntegrable u v
  have e : ∫ y in (0:ℝ)..(w+m*t), D (x+t) y = (∫ y in (-(κ*t))..0, D (x+t) (y+κ*t)) +
      (∫ y in (0:ℝ)..w, D (x+t) (y+κ*t)) + ∫ y in w..(w+m*t-κ*t), D (x+t) (y+κ*t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _),
      intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _),
      intervalIntegral.integral_comp_add_right (fun y => D (x+t) y)]
    congr 1 <;> ring
  have k1 : |∫ y in (-(κ*t))..0, D (x+t) (y+κ*t)| ≤ m₀*|t| := by
    refine (pr_cota (fun y => h0 _ _) _ _).trans (mul_le_mul_of_nonneg_left ?_ hm0)
    rw [zero_sub,neg_neg,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hκ
  have k2 : |∫ y in w..(w+m*t-κ*t), D (x+t) (y+κ*t)| ≤ m₀*(2*|t|) := by
    refine (pr_cota (fun y => h0 _ _) _ _).trans (mul_le_mul_of_nonneg_left ?_ hm0)
    rw [show w+m*t-κ*t-w = (m-κ)*t by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
  have k3 : |(∫ y in (0:ℝ)..w, D (x+t) (y+κ*t)) - ∫ y in (0:ℝ)..w, D x y| ≤ m₁ := by
    rw [← intervalIntegral.integral_sub (ig _ _) ((hc x).intervalIntegrable _ _)]
    refine (pr_cota h1 _ _).trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right hm1 hw
  rw [e,show ∀ p q r s : ℝ, p+q+r-s = p+(q-s)+r by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 k3)) k2).trans ?_)
  linarith

/-- La diferencia que cae en un factor: se deja quieta con el paso (t, κ t), y los otros dos se mueven O(t). -/
theorem pr_caso {A P Q : Peso} (hf : Entera B f) (hA : pr_Rumbo A) (hP : pr_Buena B P) (hQ : pr_Buena B Q)
    {m w x : ℝ} (hm : |m| ≤ 1) (hw : |w| ≤ 1) (s t : ℝ) :
    |(∫ y in (0:ℝ)..(w+m*t), (f (A (x+t+s) y) - f (A (x+t) y)) * P (x+t) y * Q (x+t) y) -
      ∫ y in (0:ℝ)..w, (f (A (x+s) y) - f (A x y)) * P x y * Q x y| ≤ 9*(B^3*(|s| * |t|)) := by
  have hB := hf.1
  obtain ⟨κ,hκ,hq⟩ := hA.2
  have k0 (x y : ℝ) : |f (A (x+s) y) - f (A x y)| ≤ B*|s| := by
    refine (hf.2.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have := hA.1 x y s 0
    rwa [add_zero,abs_zero,mul_zero,add_zero] at this
  have kt : |κ*t| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hκ
  have mueve {R : Peso} (hR : pr_Buena B R) (y : ℝ) : |R (x+t) (y+κ*t) - R x y| ≤ B*(3*|t|) :=
    (hR.2 x y t (κ*t)).trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have c1 := (hA.buena hf s).continua
  have c2 : ∀ x, Continuous fun y => f (A x y) := fun x => by
    have := (hA.buena hf 0).continua x
    simpa only [add_zero] using this
  refine (pr_corre (D := fun x y => (f (A (x+s) y) - f (A x y)) * P x y * Q x y) (m₀ := B*|s| * B*B)
    (m₁ := B*|s| * (B*(3*|t|)*B + B*(B*(3*|t|)))) (κ := κ)
    (fun x => (((c1 x).sub (c2 x)).mul (hP.continua x)).mul (hQ.continua x))
    (fun x y => pr_por (pr_por (k0 x y) (hP.1 x y)) (hQ.1 x y)) hκ hm hw fun y => ?_).trans (le_of_eq (by ring))
  have e1 : A (x+t+s) (y+κ*t) = A (x+s) y := by rw [show x+t+s = x+s+t by ring]; exact hq _ _ _
  dsimp only
  rw [e1,hq x y t,show ∀ k p q p' q' : ℝ, k*p*q - k*p'*q' = k*((p-p')*q + p'*(q-q')) by intros; ring]
  exact pr_por (k0 x y) ((abs_add_le _ _).trans (add_le_add (pr_por (mueve hP y) (hQ.1 _ _))
    (pr_por (hP.1 _ _) (mueve hQ y))))

/-- Lema de las dos diferencias, con un extremo fijo en cero y el otro afín. -/
theorem pr_extremo {h : ℝ → ℝ} (hf : Entera B f) (hg : Entera B g) (hh : Entera B h) {A₁ A₂ A₃ : Peso}
    (h₁ : pr_Rumbo A₁) (h₂ : pr_Rumbo A₂) (h₃ : pr_Rumbo A₃) {J w : ℝ → ℝ} {m : ℝ} (hm : |m| ≤ 1)
    (hw : ∀ x s, w (x+s) = w x + m*s)
    (hJ : ∀ x, J x = ∫ y in (0:ℝ)..w x, f (A₁ x y) * g (A₂ x y) * h (A₃ x y)) {x : ℝ} (hx : |w x| ≤ 1) :
    |J x| ≤ B^3 ∧ (∀ s, |J (x+s) - J x| ≤ 4*(B^3*|s|)) ∧
      ∀ s t, |J (x+s+t) - J (x+s) - (J (x+t) - J x)| ≤ 36*(B^3*(|s| * |t|)) := by
  have hB := hf.1
  let G : Peso := fun x y => f (A₁ x y) * g (A₂ x y) * h (A₃ x y)
  have b1 := h₁.buena hf
  have b2 := h₂.buena hg
  have b3 := h₃.buena hh
  have b1' : pr_Buena B fun x y => f (A₁ x y) := by simpa only [add_zero] using b1 0
  have b2' : pr_Buena B fun x y => g (A₂ x y) := by simpa only [add_zero] using b2 0
  have b3' : pr_Buena B fun x y => h (A₃ x y) := by simpa only [add_zero] using b3 0
  have cG (x : ℝ) : Continuous (G x) := ((b1'.continua x).mul (b2'.continua x)).mul (b3'.continua x)
  have iG (x u v : ℝ) : IntervalIntegrable (G x) volume u v := (cG x).intervalIntegrable u v
  have G0 (x y : ℝ) : |G x y| ≤ B^3 := (pr_por (pr_por (b1'.1 x y) (b2'.1 x y)) (b3'.1 x y)).trans_eq (by ring)
  have G1 (x y s t : ℝ) : |G (x+s) (y+t) - G x y| ≤ 3*(B^3*(|s|+2*|t|)) := by
    simp only [G]
    rw [show ∀ p q r p' q' r' : ℝ, p*q*r - p'*q'*r' = (p-p')*q*r + p'*(q-q')*r + p'*q'*(r-r') by intros; ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      (pr_por (pr_por (b1'.2 x y s t) (b2'.1 _ _)) (b3'.1 _ _))
      (pr_por (pr_por (b1'.1 _ _) (b2'.2 x y s t)) (b3'.1 _ _))))
      (pr_por (pr_por (b1'.1 _ _) (b2'.1 _ _)) (b3'.2 x y s t))).trans (le_of_eq (by ring)))
  -- Un paso: la parte interior y la del extremo.
  have parte (x s : ℝ) : J (x+s) - J x = (∫ y in (0:ℝ)..w x, (G (x+s) y - G x y)) +
      ∫ y in w x..w (x+s), G (x+s) y := by
    rw [hJ,hJ,intervalIntegral.integral_sub (iG _ _ _) (iG _ _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (iG (x+s) 0 (w x)) (iG (x+s) (w x) (w (x+s)))]
    ring
  have ancho (s : ℝ) : |m*s| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hm
  refine ⟨?_,fun s => ?_,fun s t => ?_⟩
  · rw [hJ]
    refine (pr_cota (G0 x) _ _).trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right (by positivity) hx
  · rw [parte]
    have k1 : |∫ y in (0:ℝ)..w x, (G (x+s) y - G x y)| ≤ 3*(B^3*|s|) := by
      refine (pr_cota (m := 3*(B^3*|s|)) (fun y => ?_) _ _).trans ?_
      · have := G1 x y s 0
        rwa [add_zero,abs_zero,mul_zero,add_zero] at this
      · rw [sub_zero]; exact mul_le_of_le_one_right (by positivity) hx
    have k2 : |∫ y in w x..w (x+s), G (x+s) y| ≤ B^3*|s| := by
      refine (pr_cota (G0 (x+s)) _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hw,add_sub_cancel_left]; exact ancho s
    refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  · have r : x+s+t = x+t+s := by ring
    have e : J (x+s+t) - J (x+s) - (J (x+t) - J x) = (J (x+t+s) - J (x+t)) - (J (x+s) - J x) := by rw [r]; ring
    have hwt : w (x+t) = w x + m*t := hw x t
    -- La parte interior se reparte entre los tres factores.
    have tres (z u : ℝ) : ∫ y in (0:ℝ)..u, (G (z+s) y - G z y) =
        (∫ y in (0:ℝ)..u, (f (A₁ (z+s) y) - f (A₁ z y)) * g (A₂ z y) * h (A₃ z y)) +
        (∫ y in (0:ℝ)..u, (g (A₂ (z+s) y) - g (A₂ z y)) * f (A₁ (z+s) y) * h (A₃ z y)) +
        ∫ y in (0:ℝ)..u, (h (A₃ (z+s) y) - h (A₃ z y)) * f (A₁ (z+s) y) * g (A₂ (z+s) y) := by
      have c1 := b1'.continua z
      have c2 := b2'.continua z
      have c3 := b3'.continua z
      have d1 := (b1 s).continua z
      have d2 := (b2 s).continua z
      have d3 := (b3 s).continua z
      rw [← intervalIntegral.integral_add,← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [G]; ring
      · exact (((((d1.sub c1).mul c2).mul c3)).add (((d2.sub c2).mul d1).mul c3)).intervalIntegrable _ _
      · exact (((d3.sub c3).mul d1).mul d2).intervalIntegrable _ _
      · exact (((d1.sub c1).mul c2).mul c3).intervalIntegrable _ _
      · exact (((d2.sub c2).mul d1).mul c3).intervalIntegrable _ _
    have k1 := pr_caso (x := x) hf h₁ b2' b3' hm hx s t
    have k2 := pr_caso (x := x) hg h₂ (b1 s) b3' hm hx s t
    have k3 := pr_caso (x := x) hh h₃ (b1 s) (b2 s) hm hx s t
    -- La parte del extremo: el intervalo tiene largo O(s) y el integrando se mueve O(t).
    have k4 : |(∫ y in w (x+t)..w (x+t+s), G (x+t+s) y) - ∫ y in w x..w (x+s), G (x+s) y| ≤
        9*(B^3*(|s| * |t|)) := by
      have e1 : ∫ y in w (x+t)..w (x+t+s), G (x+t+s) y = ∫ y in w x..w (x+s), G (x+s+t) (y+m*t) := by
        rw [intervalIntegral.integral_comp_add_right (fun y => G (x+s+t) y),hw (x+t) s,hw x s,hwt,r]
        congr 1; ring
      have i1 (u v : ℝ) : IntervalIntegrable (fun y => G (x+s+t) (y+m*t)) volume u v :=
        ((cG (x+s+t)).comp (continuous_add_right _)).intervalIntegrable u v
      rw [e1,← intervalIntegral.integral_sub (i1 _ _) (iG _ _ _)]
      refine (pr_cota (m := 9*(B^3*|t|)) (fun y => (G1 (x+s) y t (m*t)).trans ?_) _ _).trans ?_
      · have : 0 ≤ B^3 := by positivity
        have := mul_le_mul_of_nonneg_left (ancho t) this
        linarith
      · rw [hw,add_sub_cancel_left]
        calc _ ≤ 9*(B^3*|t|)*|s| := mul_le_mul_of_nonneg_left (ancho s) (by positivity)
          _ = _ := by ring
    rw [e,parte (x+t) s,parte x s,tres,tres,hwt,← hwt]
    rw [← hwt] at k1 k2 k3
    rw [show ∀ p q r e p' q' r' e' : ℝ, p+q+r+e-(p'+q'+r'+e') = (p-p')+(q-q')+(r-r')+(e-e') by intros; ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add k1 k2)) k3)) k4).trans (le_of_eq (by ring)))

end
end ReinasTercero
