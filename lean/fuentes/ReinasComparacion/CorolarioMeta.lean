import ReinasComparacion.Base

/-!
# Cor:second

`a = d₀ + τ̄₂` y `b = d₁ + τ̄₃`. La primera hipótesis es thm:second,
`R_Q(n) = a/n + b/n² + o(n⁻²)`; la segunda es `n R_Q(n) → 𝔠`, del artículo 5.
-/

namespace ReinasComparacion
open Filter Topology
noncomputable section

def LeyCorolario : Prop :=
  ∀ (R : ℕ → ℝ) (a b cerr : ℝ),
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (R n - a / n - b / (n : ℝ) ^ 2)) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop (𝓝 cerr) →
    a = cerr ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (R n - cerr / n)) atTop (𝓝 b) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.exp (R n) - 1 - cerr / n)) atTop
      (𝓝 (b + cerr ^ 2 / 2))

end
end ReinasComparacion
