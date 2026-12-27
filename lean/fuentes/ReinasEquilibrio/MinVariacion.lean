import ReinasEquilibrio.Base

namespace ReinasEquilibrio
open ReinasEnergia Finset Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ}

/-- Variación de un solo logaritmo. -/
def minMueve {m : ℕ} (f : Fin m → ℝ) (k : Fin m) (t : ℝ) (i : Fin m) :=
  f i + if i = k then t else 0

theorem minDentro {m : ℕ} {f : Fin m → ℝ} {l u : ℝ} (hf : ∀ i, f i ∈ Icc l u)
    {k : Fin m} {t : ℝ} (ht : f k + t ∈ Icc l u) :
    ∀ i, minMueve f k t i ∈ Icc l u := by
  intro i
  by_cases h : i = k
  · subst i
    simpa [minMueve] using ht
  · simpa [minMueve,h] using hf i

theorem minSuma {m : ℕ} (f : Fin m → ℝ) (k : Fin m) (t : ℝ) :
    (∑ i, minMueve f k t i) = (∑ i, f i) + t := by
  simp [minMueve, sum_add_distrib]

theorem minDeltaExp (s t : ℝ) (b : Prop) [Decidable b] :
    Real.exp (s + if b then t else 0) =
      Real.exp s + (if b then Real.exp s else 0)*(Real.exp t - 1) := by
  by_cases h : b
  · simp only [if_pos h,Real.exp_add]
    ring
  · simp [h]

theorem minExp {m : ℕ} (f : Fin m → ℝ) (k : Fin m) (t : ℝ) :
    (∑ i, Real.exp (minMueve f k t i)) =
      (∑ i, Real.exp (f i)) + Real.exp (f k)*(Real.exp t - 1) := by
  unfold minMueve
  simp_rw [minDeltaExp]
  rw [sum_add_distrib,← sum_mul]
  simp

theorem minSumaP {x y : Tabla n} {m : ℕ} (F : Fin n → Fin n → Fin m)
    (k : Fin m) (t : ℝ) (hy : ∀ i j, z y i j = z x i j + if F i j = k then t else 0) :
    (∑ i, ∑ j, p y i j) = (∑ i, ∑ j, p x i j) +
      (∑ i, ∑ j, if F i j = k then p x i j else 0)*(Real.exp t - 1) := by
  unfold p
  simp_rw [hy, minDeltaExp, sum_add_distrib,← sum_mul]

theorem minCambioR (x : Tabla n) (k : Fin n) (t : ℝ) :
    costo {x with r := minMueve x.r k t} - costo x =
      (∑ j, p x k j)*(Real.exp t - 1) - (n:ℝ)*t := by
  let y := {x with r := minMueve x.r k t}
  have hz (i j : Fin n) : z y i j = z x i j + if i = k then t else 0 := by
    simp only [z,y,minMueve]
    ring
  have hm := minSumaP (x:=x) (y:=y) (fun i _ => i) k t hz
  have hc : (∑ i, ∑ j, if i = k then p x i j else 0) =
      (∑ j, ∑ i, if i = k then p x i j else 0) := sum_comm
  rw [hc] at hm
  simp only [sum_ite_eq', Finset.mem_univ, if_true] at hm
  change costo y - costo x = _
  rw [costo,costo,hm]
  simp only [y,minSuma]
  ring

theorem minCambioC (x : Tabla n) (k : Fin n) (t : ℝ) :
    costo {x with c := minMueve x.c k t} - costo x =
      (∑ i, p x i k)*(Real.exp t - 1) - (n:ℝ)*t := by
  let y := {x with c := minMueve x.c k t}
  have hz (i j : Fin n) : z y i j = z x i j + if j = k then t else 0 := by
    simp only [z,y,minMueve]
    ring
  have hm := minSumaP (x:=x) (y:=y) (fun _ j => j) k t hz
  simp only [sum_ite_eq', Finset.mem_univ, if_true] at hm
  change costo y - costo x = _
  rw [costo,costo,hm]
  simp only [y,minSuma]
  ring

theorem minCambioD (x : Tabla n) (k : Fin (2*n)) (t : ℝ) :
    costo {x with d := minMueve x.d k t} - costo x =
      (fibra x idD k + (n:ℝ)*Real.exp (x.d k))*(Real.exp t - 1) - (n:ℝ)*t := by
  let y := {x with d := minMueve x.d k t}
  have hz (i j : Fin n) : z y i j = z x i j + if idD i j = k then t else 0 := by
    simp only [z,y,minMueve]
    ring
  have hm := minSumaP (x:=x) (y:=y) idD k t hz
  change costo y - costo x = _
  rw [costo,costo,hm]
  simp only [y,minSuma,minExp,fibra]
  ring

theorem minCambioA (x : Tabla n) (k : Fin (2*n)) (t : ℝ) :
    costo {x with a := minMueve x.a k t} - costo x =
      (fibra x idA k + (n:ℝ)*Real.exp (x.a k))*(Real.exp t - 1) - (n:ℝ)*t := by
  let y := {x with a := minMueve x.a k t}
  have hz (i j : Fin n) : z y i j = z x i j + if idA i j = k then t else 0 := by
    simp only [z,y,minMueve]
    ring
  have hm := minSumaP (x:=x) (y:=y) idA k t hz
  change costo y - costo x = _
  rw [costo,costo,hm]
  simp only [y,minSuma,minExp,fibra]
  ring

theorem minFibraPos (x : Tabla n) (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) :
    0 ≤ fibra x F k := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    ite_nonneg (Real.exp_pos _).le le_rfl


end
end ReinasEquilibrio
