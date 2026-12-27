import ReinasExistencia.Base

namespace ReinasExistencia

def LeyCola : Prop :=
  ∀ (k : ℕ) (A c : ℝ), 0 ≤ A → 0 < c →
    ErrorO k (fun n => A * Real.exp (-c*(n:ℝ)) * (1 + Real.exp (c*(n:ℝ)/2)))

def LeyColaSublineal : Prop :=
  ∀ (k : ℕ) (A c : ℝ), 0 ≤ A → 0 < c →
    ∀ b : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, b n ≤ ε * (n:ℝ)) →
    ErrorO k (fun n => A * Real.exp (-c*(n:ℝ)) * (1 + Real.exp (b n)))

end ReinasExistencia
