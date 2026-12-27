import ReinasTercero.Regular

/-!
# Desplazamientos paralelos, 3: el factor de normalización

El factor h^d se quita al nivel de las sucesiones: si u = O(n^d) y una diferencia iterada suya es O(n^(d-3)), la
sucesión h^d u es `Pares 3`. Así el resto de la prueba trabaja con la suma sin normalizar.
-/
namespace ReinasTercero
open Finset ReinasExistencia
noncomputable section

/-- u es O(n^e) y su diferencia iterada K veces es O(n^(e-3)). -/
def pa_Bien (e K : ℕ) (u : ℕ → ℝ) : Prop := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
  |u n| ≤ C*(n:ℝ)^e ∧ |dif2^[K] u n| ≤ C*((n:ℝ)^e/(n:ℝ)^3)

theorem pa_difEscala (c : ℝ) (u : ℕ → ℝ) (n k : ℕ) :
    ∀ i, dif1^[k] (fun i => c*u (n+2*i)) i = c*dif2^[k] u (n+2*i) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dif1,dif2,ih,ih]
    rw [show n+2*(i+1) = n+2*i+2 by ring]; ring

/-- La tercera diferencia de n/(n + 2i). -/
theorem pa_difInversa {n : ℕ} (hn : 0 < n) (i : ℕ) :
    |dif1^[3] (fun i : ℕ => (n:ℝ)/((n+2*i:ℕ):ℝ)) i| ≤ 48/(n:ℝ)^3 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have e : dif1^[3] (fun i : ℕ => (n:ℝ)/((n+2*i:ℕ):ℝ)) i =
      -(48*n/(((n:ℝ)+2*i)*(n+2*i+2)*(n+2*i+4)*(n+2*i+6))) := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,dif1]
    push_cast
    have h0 : (n:ℝ)+2*i ≠ 0 := by positivity
    have h1 : (n:ℝ)+2*i+2 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2*i+4 ≠ 0 := by positivity
    have h3 : (n:ℝ)+2*i+6 ≠ 0 := by positivity
    rw [show (n:ℝ)+2*(i+1) = n+2*i+2 by ring,show (n:ℝ)+2*(i+1+1) = n+2*i+4 by ring,
      show (n:ℝ)+2*(i+1+1+1) = n+2*i+6 by ring]
    field_simp; ring
  rw [e,abs_neg,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (n:ℝ)*(n*n*n) ≤ (n+2*i)*(n+2*i+2)*(n+2*i+4)*(n+2*i+6) := by
    rw [show (n:ℝ)*(n*n*n) = n*n*n*n by ring]
    gcongr <;> linarith
  calc _ = 48*((n:ℝ)*(n*n*n)) := by ring
    _ ≤ _ := by linarith

/-- Un factor 1/n baja un grado y gasta tres diferencias. -/
theorem pa_factorUno {e K : ℕ} {u : ℕ → ℝ} (h : pa_Bien (e+1) K u) :
    pa_Bien e (3+K) fun n => 1/(n:ℝ)*u n := by
  obtain ⟨C,N,hC,h⟩ := h
  obtain ⟨c,hc,hd⟩ := difPor (ContinuousLinearMap.mul ℝ ℝ) 3 K
  let P : ℝ := C*(1+2*(3+K:ℕ))^(e+1)
  have hP : 0 ≤ P := by positivity
  refine ⟨C+c*((1+P)*(48+P)),N,by positivity,fun n hn hp => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
  have r0 : 0 ≤ c*((1+P)*(48+P)) := by positivity
  constructor
  · rw [abs_mul,abs_of_pos (by positivity)]
    calc _ ≤ 1/(n:ℝ)*(C*(n:ℝ)^(e+1)) := mul_le_mul_of_nonneg_left (h n hn hp).1 (by positivity)
      _ = C*(n:ℝ)^e := by rw [pow_succ]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · let a : ℕ → ℝ := fun i => (n:ℝ)/((n+2*i:ℕ):ℝ)
    let b : ℕ → ℝ := fun i => 1/(n:ℝ)^(e+1)*u (n+2*i)
    have tam (i : ℕ) (hi : i ≤ 3+K) : ((n+2*i:ℕ):ℝ)^(e+1) ≤ (1+2*(3+K:ℕ))^(e+1)*(n:ℝ)^(e+1) := by
      rw [← mul_pow]
      have : (i:ℝ) ≤ (3+K:ℕ) := by exact_mod_cast hi
      have h2 : (i:ℝ) ≤ (3+K:ℕ)*n := this.trans (le_mul_of_one_le_right (by positivity) hu)
      gcongr
      push_cast at h2 ⊢
      linarith
    have ha (i : ℕ) (_ : i ≤ 3+K) : ‖a i‖ ≤ 1+P := by
      have h1 : a i ≤ 1 := by
        refine (div_le_one (by positivity)).mpr ?_
        push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      rw [Real.norm_of_nonneg (by positivity)]; linarith
    have hb (i : ℕ) (hi : i ≤ 3+K) : ‖b i‖ ≤ 1+P := by
      have h1 := (h (n+2*i) (by omega) (by omega)).1.trans (mul_le_mul_of_nonneg_left (tam i hi) hC)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
      calc _ ≤ 1/(n:ℝ)^(e+1)*(C*((1+2*(3+K:ℕ))^(e+1)*(n:ℝ)^(e+1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = P := by simp only [P]; field_simp; ring
        _ ≤ _ := by linarith
    have ha3 (i : ℕ) (_ : i+3 ≤ 3+K) : ‖dif1^[3] a i‖ ≤ (48+P)/(n:ℝ)^3 :=
      (pa_difInversa hp i).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hbK (i : ℕ) (hi : i+K ≤ 3+K) : ‖dif1^[K] b i‖ ≤ (48+P)/(n:ℝ)^3 := by
      have h1 := (h (n+2*i) (by omega) (by omega)).2
      have h2 : C*(((n+2*i:ℕ):ℝ)^(e+1)/((n+2*i:ℕ):ℝ)^3) ≤
          C*((1+2*(3+K:ℕ))^(e+1)*(n:ℝ)^(e+1)/(n:ℝ)^3) := by
        refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (tam i (by omega)) (by positivity) ?_) hC
        gcongr; omega
      rw [pa_difEscala,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
      calc _ ≤ 1/(n:ℝ)^(e+1)*(C*((1+2*(3+K:ℕ))^(e+1)*(n:ℝ)^(e+1)/(n:ℝ)^3)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = P/(n:ℝ)^3 := by simp only [P]; field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 := hd (3+K) a b (1+P) ((48+P)/(n:ℝ)^3) (by positivity) (by positivity) ha hb ha3 hbK 0 (by omega)
    have e1 : (fun i => ContinuousLinearMap.mul ℝ ℝ (a i) (b i)) =
        fun i => 1/(n:ℝ)^e*(fun n : ℕ => 1/(n:ℝ)*u n) (n+2*i) := by
      funext i
      have : ((n+2*i:ℕ):ℝ) ≠ 0 := by positivity
      simp only [ContinuousLinearMap.mul_apply',a,b,pow_succ]
      field_simp; ring
    have e2 := pa_difEscala (1/(n:ℝ)^e) (fun n : ℕ => 1/(n:ℝ)*u n) n (3+K) 0
    rw [Nat.mul_zero,Nat.add_zero] at e2
    rw [e1,e2,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity),one_div,
      inv_mul_le_iff₀ (by positivity)] at h3
    calc _ ≤ _ := h3
      _ = c*((1+P)*(48+P))*((n:ℝ)^e/(n:ℝ)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem pa_factorTodo (e : ℕ) : ∀ (K : ℕ) (u : ℕ → ℝ), pa_Bien e K u →
    ∃ K', pa_Bien 0 K' fun n => (1/(n:ℝ))^e*u n := by
  induction e with
  | zero => intro K u h; exact ⟨K,by simpa using h⟩
  | succ e ih =>
    intro K u h
    obtain ⟨K',h'⟩ := ih _ _ (pa_factorUno h)
    refine ⟨K',?_⟩
    convert h' using 2 with n
    rw [pow_succ]; ring

/-- Con el factor h^e, una sucesión O(n^e) con una diferencia iterada O(n^(e-3)) es `Pares 3`. -/
theorem pa_factor {e K : ℕ} {u : ℕ → ℝ} (h : pa_Bien e K u) : Pares 3 fun n => (1/(n:ℝ))^e*u n := by
  obtain ⟨K',C,N,hC,h⟩ := pa_factorTodo e K u h
  refine ⟨K',C,N,hC,fun n hn hp => ?_⟩
  have := (h n hn hp).2
  rwa [pow_zero,mul_one_div] at this

end
end ReinasTercero
