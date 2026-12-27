import Elemental
import ReinasC2Articulo.Segundo

/-! # El segundo coeficiente, con sus constantes como límites

`C1 d₀ d₁` dice que n(d₀(n)-d₀) → 0 y d₁(n) → d₁, donde d₀(n) y d₁(n) son los coeficientes del cambio de punto
estacionario. `B τ₂ τ₃` dice que n(n𝓑₁-τ₂) → 0 y n²𝓑₂ → τ₃, donde 𝓑₁ y 𝓑₂ son las sumas de contracciones de
costes uno y dos. El conteo, la entropía, su maximizador y ℓ_n son los de `Elemental`. -/
namespace ReinasSegundo
open ReinasC2Articulo.Segundo

/-- log Q(n) = ℓ_n + (d₀+τ₂)/n + (d₁+τ₃)/n² + o(1/n²). -/
def FormulaSegundo : Prop := ∃ d₀ d₁ τ₂ τ₃ : ℝ, C1 d₀ d₁ ∧ B τ₂ τ₃ ∧
  ∀ p : (n : ℕ) → Fin n → Fin n → ℝ, (∃ N, ∀ n ≥ N, Elemental.Maximo (p n)) →
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |Real.log (Elemental.cuenta n) - (Elemental.ell n (p n) + (d₀+τ₂)/n + (d₁+τ₃)/n^2)| ≤ ε/(n:ℝ)^2

end ReinasSegundo
