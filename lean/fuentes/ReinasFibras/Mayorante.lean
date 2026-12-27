import ReinasFibras.Permutaciones
namespace ReinasFibras.Ramas
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 900000

variable {a t q : ℝ} {H : ℕ → ℝ} {d m : ℕ}

/-- En una aplicación, t es el número de índices dividido por el coste
de tres caminos. La identidad combinatoria se conserva como hipótesis. -/
structure Sucesion (t : ℝ) (H : ℕ → ℝ) : Prop where
  vacio : H 0 = 1
  uno : H 1 = 0
  paso : ∀ k : ℕ, H (k+2) = ((k:ℝ)+1) * (H (k+1) + t * H k)

/-- Se deja libre a>1. La desigualdad pierde exactamente un cuadrado. -/
theorem cuadrado (x y a : ℝ) :
    (a-1)*(x+y)^2 ≤ a*x^2 + (a-1)*a*y^2 := by
  linarith only [sq_nonneg (x-(a-1)*y)]

def peso (a t : ℝ) (m : ℕ) : ℝ :=
  (m.factorial:ℝ) * (a*t)^m

theorem crece (a t : ℝ) (m : ℕ) :
    peso a t (m+1) = ((m:ℝ)+1)*(a*t)*peso a t m := by
  simp only [peso,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  ring

theorem paso (h : Sucesion t H) (ha : 1 < a) (ht : 0 < t)
    (hs : ((m:ℝ)+1)*a ≤ (a-1)^2*t)
    (h₀ : H m ^ 2 ≤ peso a t m) (h₁ : H (m+1) ^ 2 ≤ peso a t (m+1)) :
    H (m+2) ^ 2 ≤ peso a t (m+2) := by
  have hp : 0 < a := by linarith
  have hh : 0 < a-1 := sub_pos.mpr ha
  have hc : 0 ≤ peso a t m := by unfold peso; positivity
  have hu : a^2 * ((m:ℝ)+1) * t + (a-1)*a*t^2 ≤ (a-1)*(a*t)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ a*t by positivity)]
  rw [h.paso,mul_pow,crece _ _ (m+1),crece _ _ m,Nat.cast_succ]
  rw [crece _ _ m] at h₁
  apply le_of_mul_le_mul_left _ hh
  rw [← mul_assoc,mul_comm (a-1),mul_assoc]
  have e := (cuadrado (H (m+1)) (t*H m) a).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
     (mul_le_mul_of_nonneg_left
      (show (t * H m)^2 ≤ t^2 * peso a t m by
        rw [mul_pow];exact mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
       (by positivity)))
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg ((m:ℝ)+1))).trans ?_
  apply le_trans (b := ((m:ℝ)+1)^2 * ((a-1)*(a*t)^2) * peso a t m)
  · have v := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sq_nonneg ((m:ℝ)+1))) hc
    convert v using 1
    ring
  · have v : 0 ≤ ((m:ℝ)+1)*(a-1)*(a*t)^2*peso a t m := by positivity
    linarith only [v]

theorem factorial (h : Sucesion t H) (ha : 1 < a) (ht : 0 < t)
    (hs : (m:ℝ)*a ≤ (a-1)^2*t) : H m ^ 2 ≤ peso a t m := by
  have hp : 0 < a := by linarith
  induction m using Nat.twoStepInduction with
  | zero => simp [h.vacio,peso]
  | one => rw [h.uno,zero_pow (by decide : 2 ≠ 0)]; unfold peso; positivity
  | more k h₀ h₁ =>
    simp only [Nat.cast_add,Nat.cast_ofNat] at hs
    have hk : ((k:ℝ)+1)*a ≤ (a-1)^2*t := by linarith
    exact paso h ha ht hk (h₀ (by linarith)) (h₁ (by simpa using hk))

def majorada (q t : ℝ) (H : ℕ → ℝ) (m : ℕ) :=
  q^m * H m ^ 2 / ((m.factorial:ℝ)*t^m)

theorem geometrica (h : Sucesion t H) (ha : 1 < a) (ht : 0 < t) (hq : 0 ≤ q)
    (hs : (m:ℝ)*a ≤ (a-1)^2*t) :
    majorada q t H m ≤ (a*q)^m := by
  rw [majorada,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (factorial h ha ht hs) (pow_nonneg hq _)).trans_eq ?_
  unfold peso
  rw [mul_pow,mul_pow]
  ring

theorem acumulada (h : Sucesion t H) (ha : 1 < a) (ht : 0 < t) (hq : 0 ≤ q)
    (hr : a*q < 1) (hs : (d:ℝ)*a ≤ (a-1)^2*t) :
    ∑ m ∈ range (d+1), majorada q t H m ≤ 1/(1-a*q) := by
  have hp : 0 < a := by linarith
  have hx : 0 ≤ a*q := by positivity
  refine (sum_le_sum (g:=fun m => (a*q)^m) (fun m hm => ?_)).trans ?_
  · apply geometrica h ha ht hq
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm) :
      (m:ℝ) ≤ d) hp.le).trans hs
  · rw [le_div_iff₀ (sub_pos.mpr hr),geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hx _)

theorem ventana (ha : 1 < a) {U : ℝ} (hU : 0 < U) (K : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ K * Real.sqrt s →
      (m:ℝ)*a ≤ (a-1)^2 * ((s:ℝ)/U^3) := by
  have hp : 0 < a := by linarith
  have hg : 0 < (a-1)^2 := pow_pos (sub_pos.mpr ha) _
  have hv : 0 < U^3 := by positivity
  let R := K*a*U^3/(a-1)^2
  have h₀ : ∀ᶠ s : ℕ in atTop, R^2 ≤ (s:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h₀] with s hs
  intro m hm
  have hs' : R ≤ Real.sqrt s := Real.le_sqrt_of_sq_le hs
  have hu := (div_le_iff₀ hg).mp hs'
  refine (mul_le_mul_of_nonneg_right hm hp.le).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ hv]
  have h := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (s:ℝ))
  calc
    _ = K*a*U^3 * Real.sqrt s := by ring
    _ ≤ _ := h
    _ = _ := by rw [mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring

theorem noNegativa (ht : 0 < t) (hq : 0 ≤ q) (H : ℕ → ℝ) (i : ℕ) :
    0 ≤ majorada q t H i := by unfold majorada; positivity

end
end ReinasFibras.Ramas
