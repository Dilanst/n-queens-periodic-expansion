import ReinasEmpareja

/-! Perturbación de la solución centrada bajo una transposición de columnas.
El intercambio actúa antes de σ, que lleva las columnas a las filas. -/
namespace ReinasNexos.Intercambia
open Finset ReinasEmpareja.Prescribe
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {G : Perm s → Fin s → Fin s → ℝ} {B : ℝ}

abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℝ

def centro (D : Fin s → Fin s → ℝ) : Mat s :=
  Matrix.of fun i j => D i j - (s:ℝ)⁻¹

def giroFilas (σ : Perm s) : Mat s :=
  Matrix.of fun c k => if k = σ c then 1 else 0

def solucion (G : Perm s → Fin s → Fin s → ℝ) (σ : Perm s) : Mat s :=
  Matrix.of (G σ)

theorem fila (σ : Perm s) (Z : Mat s) (c j : Fin s) :
    (giroFilas σ * Z) c j = Z (σ c) j := by
  simp [Matrix.mul_apply,giroFilas,ite_mul]

/-- Tras permutar las filas de la solución, cada columna sigue sumando
cero. Por ello también se puede centrar D en el término matricial. -/
theorem ecuacion
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hz : ∀ σ j, ∑ i, G σ i j = 0) (σ : Perm s) :
    (1 - centro D * giroFilas σ) * solucion G σ = centro D := by
  rw [sub_mul,one_mul,mul_assoc]
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply]
  simp only [fila,centro,solucion,Matrix.of_apply,sub_mul,sum_sub_distrib,
    ← mul_sum,Equiv.sum_comp σ (fun i => G σ i j),hz,mul_zero,sub_zero]
  exact sub_eq_iff_eq_add.mpr (he σ i j)

/-- Una inversa por la derecha se obtiene de la propia ecuación.
En dimensión finita es también una inversa por la izquierda. -/
theorem inversa {A P X : Mat s} (hx : (1 - A * P) * X = A) :
    (1 + X * P) * (1 - A * P) = 1 := by
  apply Matrix.mul_eq_one_comm.mpr
  rw [mul_add,mul_one,← mul_assoc _ X P,hx,sub_add_cancel]

theorem diferencia {A P Q X Y : Mat s}
    (hx : (1 - A * P) * X = A) (hy : (1 - A * Q) * Y = A) :
    X - Y = X * ((P - Q) * Y) := by
  have hi := inversa hx
  have ha : (1 + X * P) * A = X := by
    rw [← hx,← mul_assoc,hi,one_mul]
  have hb : A - (1 - A * P) * Y = A * ((P - Q) * Y) := by
    calc
      _ = (1 - A * Q) * Y - (1 - A * P) * Y := by rw [hy]
      _ = _ := by rw [← sub_mul,sub_sub_sub_cancel_left,← mul_sub,mul_assoc]
  calc
    _ = (1 + X * P) * (A - (1 - A * P) * Y) := by
      rw [mul_sub,ha,← mul_assoc,hi,one_mul]
    _ = _ := by rw [hb,← mul_assoc,ha]

theorem dosColumnas (x y : Fin s → ℝ) (σ : Perm s) (a b : Fin s) :
    (∑ c, x c * (y (σ c) - y (mueve a b σ c))) =
      (x a - x b) * (y (σ a) - y (σ b)) := by
  by_cases h : a = b
  · subst b
    simp [mueve]
  have hh (c : Fin s) :
      x c * (y (σ c) - y (mueve a b σ c)) =
      (if c = a then x a * (y (σ a) - y (σ b)) else 0) +
      (if c = b then x b * (y (σ b) - y (σ a)) else 0) := by
    by_cases ha : c = a
    · subst c
      simp [mueve,h]
    by_cases hb : c = b
    · subst c
      simp [mueve,Ne.symm h]
    simp [mueve,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  simp only [hh,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

theorem producto
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hz : ∀ σ j, ∑ i, G σ i j = 0) (σ : Perm s) (a b i j : Fin s) :
    G σ i j - G (mueve a b σ) i j =
      (G σ i a - G σ i b) * (G (mueve a b σ) (σ a) j - G (mueve a b σ) (σ b) j) := by
  let τ := mueve a b σ
  have hm := diferencia (ecuacion he hz σ) (ecuacion he hz τ)
  have h : (solucion G σ - solucion G τ) i j =
      (solucion G σ * ((giroFilas σ - giroFilas τ) * solucion G τ)) i j :=
    congrArg (fun Z : Mat s => Z i j) hm
  rw [Matrix.sub_apply,Matrix.mul_apply,sub_mul] at h
  simp only [Matrix.sub_apply,fila,solucion,Matrix.of_apply] at h
  exact h.trans (dosColumnas (G σ i) (fun k => G τ k j) σ a b)

theorem cota
    (he : ∀ σ i j, G σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G σ (σ c) j)
    (hz : ∀ σ j, ∑ i, G σ i j = 0)
    (hg : ∀ σ i j, |G σ i j| ≤ B/s) (σ : Perm s) (a b i j : Fin s) :
    |G σ i j - G (mueve a b σ) i j| ≤ 4*(B/s)^2 := by
  have h (τ : Perm s) (k l u v : Fin s) :
      |G τ k l - G τ u v| ≤ 2*(B/s) :=
    (abs_sub _ _).trans ((add_le_add (hg τ k l) (hg τ u v)).trans_eq (two_mul _).symm)
  rw [producto he hz σ a b i j,abs_mul]
  have h₁ := h σ i a i b
  have h₂ := h (mueve a b σ) (σ a) j (σ b) j
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq (by ring)

end
end ReinasNexos.Intercambia
