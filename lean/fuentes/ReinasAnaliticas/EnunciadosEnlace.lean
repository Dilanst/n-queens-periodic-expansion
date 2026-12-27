import ReinasAnaliticas.Enunciados
import ReinasAnaliticas.EnunciadosRecintos

/-!
La indexación comienza en el coeficiente 1. Cada orden tiene sus
propios umbral, periodo y constante. No se impone un periodo común.
-/
namespace ReinasAnaliticas
noncomputable section
open Recintos

def parcial (a : ℕ → ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, a (i+1) n / (n:ℝ)^(i+1)

def Desarrollo (R : ℕ → ℝ) (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ p : ℕ, 0 < p ∧ Periodo (a j) p) ∧
  ∀ k : ℕ, 1 ≤ k → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, N ≤ n → 0 < n → |R n - parcial a k n| ≤ C/(n:ℝ)^(k+1)

def Unicidad : Prop :=
  ∀ (R : ℕ → ℝ) (a d : ℕ → ℕ → ℝ), Desarrollo R a → Desarrollo R d →
  ∀ k : ℕ, 1 ≤ k → a k = d k

/-- Consecuencia para el coeficiente 3 y la curvatura. Las filas y las
dos integrales son premisas independientes del desarrollo asintótico. -/
def Enlace : Prop :=
  ∀ (Q logPred : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (a₁ a₂ K B b JR JD : ℝ) (xs : List ℝ),
    Desarrollo (residuoLog Q logPred) a →
    (∀ n, a 1 n = a₁) → (∀ n, a 2 n = a₂) → a 3 = c3 K B b →
    Cubiertas xs → B = xs.sum → Integrales JR JD → b = (8*JR+4*JD)/3 →
    Minimo (a 3) 6 ∧ Separacion (a 3) ∧
    407/10000 < a 3 1 - a 3 0 ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 2/25 < signo n * D (residuoLog Q logPred) n

/-- La extracción de un coeficiente por clase se controla a orden k fijo. -/
def Recuperacion : Prop :=
  ∀ (R : ℕ → ℝ) (a : ℕ → ℕ → ℝ), Desarrollo R a →
    ∀ k : ℕ, 1 ≤ k → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ n : ℕ, N ≤ n → 0 < n →
      |(n:ℝ)^k * (R n - parcial a (k-1) n) - a k n| ≤ C/n
end
end ReinasAnaliticas
