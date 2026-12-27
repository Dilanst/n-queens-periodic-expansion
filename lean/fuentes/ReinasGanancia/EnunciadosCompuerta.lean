import ReinasGanancia.EnunciadosNivel

namespace ReinasGanancia
open ReinasTaylor Set

/-- Los extremos físicos y los de la carta solo deben coincidir en la pieza. -/
def LeyCompuerta : Prop :=
  ∀ {a b : ℝ} {L R : ℤ} {σ : ℝ} {p : ℕ} {u v u' v' f : ℝ → ℝ} {F : Peso},
    (L:ℝ) ≤ a → a ≤ b → b ≤ (R:ℝ) → Antes a b u v →
    (∀ x ∈ Icc a b, u x = u' x) → (∀ x ∈ Icc a b, v x = v' x) →
    (∃ B, Cero (L:ℝ) R B f) → Ecuacion L R σ f u' v' F →
    (∀ G, Tramo a b u v F G → Reg a b (p+1) (valor G u v)) →
    Reg a b (p+1) f

end ReinasGanancia
