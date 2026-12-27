import ReinasTercero.DoceValorC

/-! # La parte principal de las doce parejas, cuarta parte: sumas de Riemann y envolturas del perfil

El perfil se prolonga a todo el plano con la misma cota y la misma constante de Lipschitz, y así no hay que
vigilar los extremos. La suma en una línea se compara con la integral con error O(1/n). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia
noncomputable section
open scoped Classical

/-! ## 1. Productos de cuatro factores -/

theorem dv_cuatro {x y : Fin 4 → ℝ} {B : ℝ} (hx : ∀ k, |x k| ≤ B) (hy : ∀ k, |y k| ≤ B) :
    |∏ k, x k - ∏ k, y k| ≤ B^3 * ∑ k, |x k - y k| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  have e : ∏ k, x k - ∏ k, y k = (x 0 - y 0) * (x 1 * x 2 * x 3) + (x 1 - y 1) * (y 0 * x 2 * x 3) +
      (x 2 - y 2) * (y 0 * y 1 * x 3) + (x 3 - y 3) * (y 0 * y 1 * y 2) := by
    simp only [Fin.prod_univ_four]; ring
  have t {p q r : ℝ} (hp : |p| ≤ B) (hq : |q| ≤ B) (hr : |r| ≤ B) (d : ℝ) : |d * (p*q*r)| ≤ B^3 * |d| := by
    rw [abs_mul,abs_mul,abs_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |p| * |q| * |r| ≤ B*B*B := mul_le_mul (mul_le_mul hp hq (abs_nonneg _) hB) hr (abs_nonneg _)
          (mul_nonneg hB hB)
      _ = B^3 := by ring
  rw [e,Fin.sum_univ_four,mul_add,mul_add,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) ?_)
  · exact t (hx 1) (hx 2) (hx 3) _
  · exact t (hy 0) (hx 2) (hx 3) _
  · exact t (hy 0) (hy 1) (hx 3) _
  · exact t (hy 0) (hy 1) (hy 2) _

theorem dv_cuatroCota {x : Fin 4 → ℝ} {B : ℝ} (hx : ∀ k, |x k| ≤ B) : |∏ k, x k| ≤ B^4 := by
  rw [Finset.abs_prod]
  calc ∏ k, |x k| ≤ ∏ _k : Fin 4, B := prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => hx k
    _ = B^4 := by simp

/-! ## 2. La suma de los puntos medios -/

/-- Suma de Riemann de una función lipschitziana, con N intervalos de largo 1/n. -/
theorem dv_riemann {Φ : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hl : ∀ t t', |Φ t' - Φ t| ≤ A*|t'-t|) {n N : ℕ}
    (hn : 0 < n) (hN : N ≤ n) :
    |(1/(n:ℝ)) * ∑ y ∈ range N, Φ (((y:ℝ)+1/2)/n) - ∫ t in (0:ℝ)..((N:ℝ)/n), Φ t| ≤ A/n := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hc : Continuous Φ := LipschitzWith.continuous (K := ⟨A,hA⟩) (LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,Real.dist_eq]; exact hl y x)
  have e := intervalIntegral.sum_integral_adjacent_intervals (f := Φ) (μ := MeasureTheory.volume)
    (a := fun k : ℕ => (k:ℝ)/n) (n := N) fun k _ => hc.intervalIntegrable _ _
  simp only [Nat.cast_zero,zero_div] at e
  rw [← e,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have k (y : ℕ) : |1/(n:ℝ) * Φ (((y:ℝ)+1/2)/n) - ∫ t in ((y:ℝ)/n)..(((y+1:ℕ):ℝ)/n), Φ t| ≤ A/n * (1/n) := by
    have d : ((y+1:ℕ):ℝ)/n - (y:ℝ)/n = 1/n := by push_cast; field_simp
    have c : ∫ _t in ((y:ℝ)/n)..(((y+1:ℕ):ℝ)/n), Φ (((y:ℝ)+1/2)/n) = 1/(n:ℝ) * Φ (((y:ℝ)+1/2)/n) := by
      rw [intervalIntegral.integral_const,d,smul_eq_mul]
    rw [← c,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A/n) fun t ht => ?_).trans_eq ?_
    · have le : (y:ℝ)/n ≤ ((y+1:ℕ):ℝ)/n := by linarith [d,one_div_pos.mpr hx]
      rw [Set.uIoc_of_le le] at ht
      rw [Real.norm_eq_abs]
      refine (hl t _).trans ?_
      rw [div_eq_mul_one_div A (n:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hA
      have m : ((y:ℝ)+1/2)/n = (y:ℝ)/n + 1/(n:ℝ)/2 := by ring
      rw [m,abs_le]
      have := ht.1; have := ht.2
      have p := one_div_pos.mpr hx
      constructor <;> linarith
    · rw [d,abs_of_pos (one_div_pos.mpr hx)]
  calc _ ≤ ∑ _y ∈ range N, A/n*(1/n) := sum_le_sum fun y _ => k y
    _ = N * (A/n*(1/n)) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ n * (A/n*(1/n)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _ = A/n := by field_simp; ring

/-! ## 3. El perfil prolongado -/

/-- Una función de dos variables acotada y lipschitziana en todo el plano. -/
structure dv_Suave (B : ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  uno : 1 ≤ B
  cota : ∀ z y, |q z y| ≤ B
  lip : ∀ z y z' y', |q z' y' - q z y| ≤ B*(|z'-z| + |y'-y|)

/-- El perfil con la coordenada larga primero. -/
def dv_pP (P : Perfil) (τ : Bool) (z y : ℝ) : ℝ := if τ then pP P y z else pP P z y

theorem dv_envuelve {P : Perfil} (hP : Fisico P) (τ : Bool) : ∃ (B : ℝ) (q : ℝ → ℝ → ℝ), dv_Suave B q ∧
    ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, dv_pP P τ z y = q z y := by
  obtain ⟨B1,h1⟩ := hP.r
  obtain ⟨B2,h2⟩ := hP.c
  obtain ⟨B3,h3⟩ := hP.d
  obtain ⟨B4,h4⟩ := hP.s
  obtain ⟨f1,g1,e1⟩ := extension (by norm_num) h1
  obtain ⟨f2,g2,e2⟩ := extension (by norm_num) h2
  obtain ⟨f3,g3,e3⟩ := extension (by norm_num) h3
  obtain ⟨f4,g4,e4⟩ := extension (by norm_num) h4
  have b1 := g1.1; have b2 := g2.1; have b3 := g3.1; have b4 := g4.1
  let B := 1+B1+B2+B3+B4
  have hB : 1 ≤ B := by simp only [B]; linarith
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let φ (z y : ℝ) : Fin 4 → ℝ := ![f1 z,f2 y,f3 (z-y),f4 (z+y)]
  let q₀ (z y : ℝ) : ℝ := ∏ k, φ z y k
  have hφ (z y : ℝ) (k : Fin 4) : |φ z y k| ≤ B := by
    fin_cases k
    · exact (g1.2.1 _).trans (by simp only [B]; linarith)
    · exact (g2.2.1 _).trans (by simp only [B]; linarith)
    · exact (g3.2.1 _).trans (by simp only [B]; linarith)
    · exact (g4.2.1 _).trans (by simp only [B]; linarith)
  have hB4 : (1:ℝ) ≤ B^4 := one_le_pow₀ hB
  have hs : dv_Suave (3*B^4) q₀ := by
    refine ⟨by linarith,fun z y => (dv_cuatroCota (hφ z y)).trans (by linarith),fun z y z' y' => ?_⟩
    refine (dv_cuatro (hφ z' y') (hφ z y)).trans ?_
    have a1 := abs_nonneg (z'-z)
    have a2 := abs_nonneg (y'-y)
    have k1 : |φ z' y' 0 - φ z y 0| ≤ B*|z'-z| := (g1.2.2 z z').trans
      (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) a1)
    have k2 : |φ z' y' 1 - φ z y 1| ≤ B*|y'-y| := (g2.2.2 y y').trans
      (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) a2)
    have k3 : |φ z' y' 2 - φ z y 2| ≤ B*(|z'-z|+|y'-y|) := by
      refine (g3.2.2 (z-y) (z'-y')).trans (mul_le_mul (by simp only [B]; linarith) ?_ (abs_nonneg _) hB0)
      rw [show z'-y'-(z-y) = (z'-z)-(y'-y) by ring]
      exact abs_sub _ _
    have k4 : |φ z' y' 3 - φ z y 3| ≤ B*(|z'-z|+|y'-y|) := by
      refine (g4.2.2 (z+y) (z'+y')).trans (mul_le_mul (by simp only [B]; linarith) ?_ (abs_nonneg _) hB0)
      rw [show z'+y'-(z+y) = (z'-z)+(y'-y) by ring]
      exact abs_add_le _ _
    rw [Fin.sum_univ_four]
    calc _ ≤ B^3 * (3*B*(|z'-z|+|y'-y|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = _ := by ring
  have he (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : pP P z y = q₀ z y := by
    simp only [q₀,φ,pP,Fin.prod_univ_four]
    rw [e1 z hz,e2 y hy,e3 (z-y) ⟨by linarith [hz.1,hy.2],by linarith [hz.2,hy.1]⟩,
      e4 (z+y) ⟨by linarith [hz.1,hy.1],by linarith [hz.2,hy.2]⟩]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,
      Matrix.cons_val_three]
    ring
  cases τ
  · exact ⟨_,q₀,hs,fun z hz y hy => he z hz y hy⟩
  · refine ⟨_,fun z y => q₀ y z,⟨hs.uno,fun z y => hs.cota y z,fun z y z' y' => ?_⟩,
      fun z hz y hy => he y hy z hz⟩
    rw [add_comm |z'-z|]
    exact hs.lip y z y' z'

end
end ReinasTercero
#print axioms ReinasTercero.dv_riemann
#print axioms ReinasTercero.dv_envuelve
