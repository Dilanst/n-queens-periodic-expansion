import ReinasEnergia.Criterio
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

structure Tabla (n : ℕ) where
  r : Fin n → ℝ
  c : Fin n → ℝ
  d : Fin (2*n) → ℝ
  a : Fin (2*n) → ℝ

def z (x : Tabla n) (i j : Fin n) :=
  x.r i + x.c j + x.d (idD i j) + x.a (idA i j)

def p (x : Tabla n) (i j : Fin n) := Real.exp (z x i j)

def fibra (x : Tabla n) (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) :=
  ∑ i, ∑ j, if F i j = k then p x i j else 0

def costo (x : Tabla n) :=
  (∑ i, ∑ j, p x i j) + (n:ℝ)*((∑ k, Real.exp (x.d k)) + ∑ k, Real.exp (x.a k)) -
  (n:ℝ)*((∑ i, x.r i) + (∑ j, x.c j) + (∑ k, x.d k) + ∑ k, x.a k)

def Caja (x : Tabla n) : Prop :=
  (∀ i, x.r i ∈ Set.Icc (-4000:ℝ) 4000) ∧ (∀ j, x.c j ∈ Set.Icc (-4000:ℝ) 4000) ∧
  (∀ k, x.d k ∈ Set.Icc (-9000:ℝ) 0) ∧ (∀ k, x.a k ∈ Set.Icc (-9000:ℝ) 0)

def Kkt (l u v s b : ℝ) := (l < v → s ≤ b) ∧ (v < u → b ≤ s)

structure Minimo (x : Tabla n) : Prop where
  caja : Caja x
  coste : costo x ≤ 5*(n:ℝ)^2
  r : ∀ i, Kkt (-4000) 4000 (x.r i) (∑ j, p x i j) n
  c : ∀ j, Kkt (-4000) 4000 (x.c j) (∑ i, p x i j) n
  d : ∀ k, Kkt (-9000) 0 (x.d k) (fibra x idD k + (n:ℝ)*Real.exp (x.d k)) n
  a : ∀ k, Kkt (-9000) 0 (x.a k) (fibra x idA k + (n:ℝ)*Real.exp (x.a k)) n

structure Exacta (x : Tabla n) : Prop where
  caja : Caja x
  r : ∀ i, ∑ j, p x i j = n
  c : ∀ j, ∑ i, p x i j = n
  d : ∀ k, fibra x idD k + (n:ℝ)*Real.exp (x.d k) = n
  a : ∀ k, fibra x idA k + (n:ℝ)*Real.exp (x.a k) = n

def LeyMinimo := ∀ n : ℕ, 128 ≤ n → ∃ x : Tabla n, Minimo x
def LeyInterior := ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Minimo x → Exacta x

def Saltos {m : ℕ} (v : Fin m → ℝ) (b : ℝ) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → |v j - v i| ≤ b

def LeySaltos := ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Exacta x →
     Saltos x.r (C/n) ∧ Saltos x.c (C/n) ∧ Saltos x.d (C/n) ∧ Saltos x.a (C/n)

def LeyPaso := LeyMinimo → LeyInterior → LeySaltos →
  ∃ U B, AproximantesNodos U B

def LeyPerfil := ∃ P, Fisico P
end
end ReinasEquilibrio
