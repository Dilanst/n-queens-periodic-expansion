import ReinasFormulas.MuestrasD

/-! # Muestras, parte E: la integral de una función lipschitziana en una línea

Para q lipschitziana y acotada en el plano, ψ_F(t) (`mu_psi`) es la integral de q en la línea de la familia F y
forma t, medida en la columna (en la fila, si F es la de las columnas). Es lipschitziana en t. Una función
lipschitziana en el cuadrado se prolonga al plano recortando las coordenadas, con las mismas constantes. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

/-! ## 1. Prolongar al plano -/

/-- Recorte al intervalo [0, 1]. -/
def mu_rec (x : ℝ) : ℝ := max 0 (min 1 x)

/-- El recorte cae en el intervalo. -/
theorem mu_recEn (x : ℝ) : mu_rec x ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

/-- El recorte no mueve los puntos del intervalo. -/
theorem mu_recFijo {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : mu_rec x = x := by
  unfold mu_rec; rw [min_eq_right h.2,max_eq_right h.1]

/-- El recorte no separa. -/
theorem mu_recLip (x y : ℝ) : |mu_rec x - mu_rec y| ≤ |x-y| := by
  have h1 := neg_abs_le (x-y)
  have h2 := le_abs_self (x-y)
  have h3 := abs_nonneg (x-y)
  unfold mu_rec
  rw [abs_le]
  simp only [max_def,min_def]
  constructor <;> split_ifs <;> linarith

/-- Lipschitziana y acotada en todo el plano. -/
structure mu_Plana (L B : ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  posL : 0 ≤ L
  posB : 0 ≤ B
  cota : ∀ x y, |q x y| ≤ B
  lip : ∀ x y x' y', |q x y - q x' y'| ≤ L * (|x-x'| + |y-y'|)

/-- Una función lipschitziana y acotada en el cuadrado, prolongada al plano. -/
theorem mu_prolonga {p : ℝ → ℝ → ℝ} {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (h : cm_Lip2 p L)
    (b : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |p x y| ≤ B) :
    mu_Plana L B fun x y => p (mu_rec x) (mu_rec y) :=
  ⟨hL,hB,fun x y => b _ (mu_recEn x) _ (mu_recEn y),fun x y x' y' =>
    (h _ _ _ _ (mu_recEn x) (mu_recEn y) (mu_recEn x') (mu_recEn y')).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mu_recLip _ _) (mu_recLip _ _)) hL)⟩

/-! ## 2. Las casillas de una línea, una detrás de otra -/

variable {n : ℕ}

/-- El margen, como suma en las casillas (f k, g k), k < N, que recorren la línea sin repetir. -/
theorem mu_camino (h : ℕ → ℕ → ℝ) (F : Fam) (v : ℤ) (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ k < N, f k < n ∧ g k < n ∧ idx F (f k) (g k) = v)
    (inj : ∀ k < N, ∀ k' < N, f k = f k' → g k = g k' → k = k')
    (sur : ∀ i < n, ∀ j < n, idx F (i:ℤ) (j:ℤ) = v → ∃ k < N, f k = i ∧ g k = j) :
    ma_Mar n (fun i j => h i j) (F,v) = (1/(n:ℝ)) * ∑ k ∈ range N, h (f k) (g k) := by
  unfold ma_Mar
  congr 1
  have e (e : Fin n × Fin n) : h e.1 e.2 * delta (F,v) (lineaC n (F,v).1 e) =
      if idx F (e.1:ℤ) (e.2:ℤ) = v then h e.1 e.2 else 0 := by
    unfold delta lineaC
    simp only [Prod.mk.injEq,true_and,eq_comm (a := v),mul_ite,mul_one,mul_zero]
  simp only [e]
  rw [← sum_filter]
  symm
  refine sum_bij (fun k hk => ((⟨f k,(hf k (mem_range.mp hk)).1⟩ : Fin n),
    (⟨g k,(hf k (mem_range.mp hk)).2.1⟩ : Fin n))) (fun k hk => ?_) (fun k hk k' hk' a => ?_) (fun e he => ?_)
    fun k hk => rfl
  · exact mem_filter.mpr ⟨mem_univ _,(hf k (mem_range.mp hk)).2.2⟩
  · have a1 := congrArg (fun e : Fin n × Fin n => (e.1:ℕ)) a
    have a2 := congrArg (fun e : Fin n × Fin n => (e.2:ℕ)) a
    exact inj k (mem_range.mp hk) k' (mem_range.mp hk') a1 a2
  · obtain ⟨k,hk,k1,k2⟩ := sur e.1 e.1.isLt e.2 e.2.isLt (mem_filter.mp he).2
    exact ⟨k,mem_range.mpr hk,Prod.ext (Fin.ext k1) (Fin.ext k2)⟩

/-- El margen de unas muestras y la integral en la línea. -/
theorem mu_lineaIntegral {q : ℝ → ℝ → ℝ} {L B : ℝ} (hq : mu_Plana L B q) (hn : 0 < n) {F : Fam} {v : ℤ} {N : ℕ}
    (f g : ℕ → ℕ) (hf : ∀ k < N, f k < n ∧ g k < n ∧ idx F (f k) (g k) = v)
    (inj : ∀ k < N, ∀ k' < N, f k = f k' → g k = g k' → k = k')
    (sur : ∀ i < n, ∀ j < n, idx F (i:ℤ) (j:ℤ) = v → ∃ k < N, f k = i ∧ g k = j)
    (hN : N ≤ n) {α β a b ρ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hρ : (N:ℝ)/n = ρ)
    (e1 : ∀ k < N, ((f k:ℝ)+1/2)/n = α + a*(((k:ℝ)+1/2)/n))
    (e2 : ∀ k < N, ((g k:ℝ)+1/2)/n = β + b*(((k:ℝ)+1/2)/n)) :
    |ma_Mar n (fun i j => q ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)) (F,v) -
      ∫ y in (0:ℝ)..ρ, q (α+a*y) (β+b*y)| ≤ 2*L/n := by
  rw [mu_camino (fun i j => q (((i:ℝ)+1/2)/n) (((j:ℝ)+1/2)/n)) F v N f g hf inj sur,← hρ]
  have e : ∑ k ∈ range N, q (((f k:ℝ)+1/2)/n) (((g k:ℝ)+1/2)/n) =
      ∑ k ∈ range N, (fun y => q (α+a*y) (β+b*y)) (((k:ℝ)+1/2)/n) :=
    sum_congr rfl fun k hk => by rw [e1 k (mem_range.mp hk),e2 k (mem_range.mp hk)]
  rw [e]
  refine dv_riemann (Φ := fun y => q (α+a*y) (β+b*y)) (mul_nonneg zero_le_two hq.posL) (fun t t' => ?_) hn hN
  refine (hq.lip _ _ _ _).trans ?_
  rw [show α+a*t'-(α+a*t) = a*(t'-t) by ring,show β+b*t'-(β+b*t) = b*(t'-t) by ring,abs_mul,abs_mul]
  have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg (t'-t))
  have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg (t'-t))
  calc _ ≤ L*(1*|t'-t| + 1*|t'-t|) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq.posL
    _ = _ := by ring

/-! ## 3. La integral en la línea de forma t -/

/-- La fila donde empieza la línea. -/
def mu_al : Fam → ℝ → ℝ
  | .R, t => t
  | .C, _ => 0
  | .D, t => max t 0
  | .A, t => min t 1

/-- La columna donde empieza la línea. -/
def mu_be : Fam → ℝ → ℝ
  | .R, _ => 0
  | .C, t => t
  | .D, t => max (-t) 0
  | .A, t => max (t-1) 0

/-- Lo que mide la línea. -/
def mu_lar : Fam → ℝ → ℝ
  | .R, _ => 1
  | .C, _ => 1
  | .D, t => 1 - |t|
  | .A, t => 1 - |t-1|

/-- La integral de q en la línea de la familia F y forma t. -/
def mu_psi (q : ℝ → ℝ → ℝ) (F : Fam) (t : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..(mu_lar F t), q (mu_al F t + mu_e F false * y) (mu_be F t + mu_e F true * y)

/-- El comienzo y la longitud de la línea son lipschitzianos en su forma. -/
theorem mu_alLip (F : Fam) (t t' : ℝ) : |mu_al F t - mu_al F t'| ≤ |t-t'| ∧ |mu_be F t - mu_be F t'| ≤ |t-t'| ∧
    |mu_lar F t - mu_lar F t'| ≤ |t-t'| := by
  have h1 := neg_abs_le (t-t')
  have h2 := le_abs_self (t-t')
  have h3 := abs_nonneg (t-t')
  cases F <;> simp only [mu_al,mu_be,mu_lar]
  · exact ⟨le_rfl,by simp,by simp⟩
  · exact ⟨by simp,le_rfl,by simp⟩
  · refine ⟨abs_max_sub_max_le_abs _ _ _,?_,?_⟩
    · refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [← abs_neg]; congr 1; ring
    · rw [show 1-|t|-(1-|t'|) = |t'|-|t| by ring,abs_sub_comm t t']
      exact abs_abs_sub_abs_le_abs_sub t' t
  · refine ⟨?_,?_,?_⟩
    · rw [abs_le]; simp only [min_def]; constructor <;> split_ifs <;> linarith
    · refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      congr 1; ring
    · rw [show 1-|t-1|-(1-|t'-1|) = |t'-1|-|t-1| by ring,abs_sub_comm t t']
      refine (abs_abs_sub_abs_le_abs_sub (t'-1) (t-1)).trans (le_of_eq ?_)
      congr 1; ring

/-- Una línea del cuadrado mide entre cero y uno. -/
theorem mu_larEn {F : Fam} {t : ℝ} (ht : t ∈ tramoL F) : 0 ≤ mu_lar F t ∧ mu_lar F t ≤ 1 := by
  cases F <;> simp only [tramoL,Set.mem_Icc] at ht <;> simp only [mu_lar]
  · norm_num
  · norm_num
  · have := abs_le.mpr ht; constructor <;> linarith [abs_nonneg t]
  · have : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    constructor <;> linarith [abs_nonneg (t-1)]

/-- Los pasos, como números reales. -/
theorem mu_eReal (F : Fam) (b : Bool) : |((mu_e F b:ℤ):ℝ)| ≤ 1 := by
  have := mu_eCota F b
  rw [abs_le]
  exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2⟩

/-- La integral es lipschitziana en la forma. -/
theorem mu_psiLip {q : ℝ → ℝ → ℝ} {L B : ℝ} (hq : mu_Plana L B q) (F : Fam) :
    cm_Lip1 (tramoL F) (mu_psi q F) (2*L+B) := by
  intro t ht t' ht'
  obtain ⟨h1,h2,h3⟩ := mu_alLip F t t'
  have hN := mu_larEn ht
  let Φ (s y : ℝ) : ℝ := q (mu_al F s + mu_e F false * y) (mu_be F s + mu_e F true * y)
  have hc (s : ℝ) : Continuous (Φ s) := LipschitzWith.continuous (K := ⟨2*L,mul_nonneg zero_le_two hq.posL⟩)
    (LipschitzWith.of_dist_le_mul fun y y' => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hq.lip _ _ _ _).trans ?_
      rw [show mu_al F s + mu_e F false * y - (mu_al F s + mu_e F false * y') = mu_e F false * (y-y') by ring,
        show mu_be F s + mu_e F true * y - (mu_be F s + mu_e F true * y') = mu_e F true * (y-y') by ring,
        abs_mul,abs_mul]
      have a1 := mul_le_mul_of_nonneg_right (mu_eReal F false) (abs_nonneg (y-y'))
      have a2 := mul_le_mul_of_nonneg_right (mu_eReal F true) (abs_nonneg (y-y'))
      calc _ ≤ L*(1*|y-y'| + 1*|y-y'|) := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hq.posL
        _ = 2*L*|y-y'| := by ring)
  have hi (s a b : ℝ) := (hc s).intervalIntegrable (μ := MeasureTheory.volume) a b
  change |(∫ y in (0:ℝ)..(mu_lar F t), Φ t y) - ∫ y in (0:ℝ)..(mu_lar F t'), Φ t' y| ≤ _
  have p1 : |(∫ y in (0:ℝ)..(mu_lar F t), Φ t y) - ∫ y in (0:ℝ)..(mu_lar F t), Φ t' y| ≤ 2*L*|t-t'| := by
    rw [← intervalIntegral.integral_sub (hi t _ _) (hi t' _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*L*|t-t'|) fun y _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      refine (hq.lip _ _ _ _).trans ?_
      rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      calc _ ≤ L*(|t-t'|+|t-t'|) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq.posL
        _ = _ := by ring
    · rw [sub_zero,abs_of_nonneg hN.1]
      exact mul_le_of_le_one_right (by have := hq.posL; positivity) hN.2
  have p2 : |(∫ y in (0:ℝ)..(mu_lar F t), Φ t' y) - ∫ y in (0:ℝ)..(mu_lar F t'), Φ t' y| ≤ B*|t-t'| := by
    rw [intervalIntegral.integral_interval_sub_left (hi t' _ _) (hi t' _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun y _ => hq.cota _ _).trans ?_
    exact mul_le_mul_of_nonneg_left h3 hq.posB
  calc _ ≤ 2*L*|t-t'| + B*|t-t'| := (abs_sub_le _ _ _).trans (add_le_add p1 p2)
    _ = _ := by ring

end
end ReinasTercero
