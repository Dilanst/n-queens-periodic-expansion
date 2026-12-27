import ReinasExistencia.EnunciadosEuler

namespace ReinasExistencia
open Finset

def LeyEscalarArbol : Prop :=
  ∀ {d p : ℕ} {f : ℕ → ℝ}, Arbol d p f → ∀ t : ℝ, Arbol d p (fun n => t * f n)

/-- Los extremos pueden necesitar nuevas expansiones. La profundidad d
se conserva en los hijos y se reduce la precisión por el grado ya usado. -/
def LeyEulerRama : Prop :=
  ∀ (d p N : ℕ) (m : ℕ → ℕ) (L C : ℝ) (F : ℕ → ℕ → ℕ → ℝ),
    0 ≤ L → 0 ≤ C →
    (∀ n ≥ N, 0 < n → ((m n):ℝ) ≤ L * n ∧ TaylorLocal p n (m n) C (F n)) →
    (∀ j : ℕ, j ≤ p → Arbol d (p-j) (fun n => F n (m n) j - F n 0 j)) →
    Arbol (d+1) p (fun n => (∑ i ∈ range (m n), F n i 1) / (n:ℝ))

end ReinasExistencia
