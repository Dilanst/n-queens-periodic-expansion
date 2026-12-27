import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {m : ℕ}

def bistocastica (p : Fin m → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, (∑ j, p i j) = 1) ∧ (∀ j, (∑ i, p i j) = 1)

def segunda (p : Fin m → Fin m → ℝ) (γ : ℝ) : Prop :=
  ∀ z : Fin m → ℝ, (∑ j, z j) = 0 →
    (∑ i, (∑ j, p i j * z j)^2) ≤ (1-γ)^2 * ∑ j, (z j)^2

/-- La constante γ proviene de σ₂ ≤ 1-γ en los vectores de media cero.
El calibre de los ejes exige sumas iguales, que no tienen por qué ser cero. -/
def LeyGapAxial : Prop :=
  ∀ {m : ℕ} {p : Fin m → Fin m → ℝ} {γ : ℝ}, 0 < m → 0 < γ → γ ≤ 1 →
    bistocastica p → segunda p γ →
    ∀ x y : Fin m → ℝ, (∑ i, x i) = (∑ j, y j) →
    γ * ((∑ i, (x i)^2) + ∑ j, (y j)^2) ≤ ∑ i, ∑ j, p i j * (x i + y j)^2

end
end ReinasMascara
