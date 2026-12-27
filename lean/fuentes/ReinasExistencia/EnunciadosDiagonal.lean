import ReinasExistencia.Base

namespace ReinasExistencia
open ReinasAnaliticas
noncomputable section

def Triangulo (A : ℕ → ℕ → ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, sumaMalla (A (i+1)) (k-1-i) n / (n:ℝ)^(i+1)

/-- No hay una hipótesis de compatibilidad entre truncaciones. -/
def IdentidadDiagonal : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℝ) (k n : ℕ), Triangulo A k n = parcial (Diagonal A) k n

def TeoremaDiagonal : Prop :=
  ∀ (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℝ),
    Transferencia R u → (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Corte (u j) (A j) p) →
    Desarrollo R (Diagonal A)

/-- Dos entradas separadas, sin suponer Desarrollo ni periodos uniformes. -/
def ExistenciaLocal : Prop :=
  ∀ (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Transferencia R u → Mallas u →
    ∃ A : ℕ → ℕ → ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Corte (u j) (A j) p) ∧
      Desarrollo R (Diagonal A) ∧
      ∀ a, Desarrollo R a → ∀ j : ℕ, 1 ≤ j → a j = Diagonal A j

def Primeras : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℝ),
    (∀ j : ℕ, 1 ≤ j → ∀ n, A j 0 n = t j) →
    (∀ j : ℕ, 1 ≤ j → ∀ n, A j 1 n = 0) →
    ∀ n, Diagonal A 1 n = t 1 ∧ Diagonal A 2 n = t 2 ∧
       Diagonal A 3 n = A 1 2 n + t 3

end
end ReinasExistencia
