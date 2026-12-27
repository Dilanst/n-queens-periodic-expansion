import ReinasExistencia.Base

/-!
En cada fila de la malla se admite un corte distinto para cada precisión.
El primer coeficiente tiene índice cero. Ninguna familia de periodos tiene
que ser uniforme en la fila, el grado o la precisión.
-/

namespace ReinasExistencia
open ReinasAnaliticas
noncomputable section

def RepeticionMalla : Prop :=
  ∀ {f : ℕ → ℝ} {p : ℕ}, Periodo f p → ∀ t r : ℕ, f (r + t * p) = f r

def CotaCiclica : Prop :=
  ∀ {f : ℕ → ℝ}, Ciclica f → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |f n| ≤ B

def TruncacionCorte : Prop :=
  ∀ {u : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {p q : ℕ},
    Corte u a q → p ≤ q → Corte u a p

def RecuperacionCorte : Prop :=
  ∀ {u : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {k : ℕ}, Corte u a k →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      |(n:ℝ)^k * (u n - ∑ i ∈ Finset.range k, a i n / (n:ℝ)^i) - a k n| ≤ C / n

def IgualdadCiclica : Prop :=
  ∀ {f g : ℕ → ℝ}, Ciclica f → Ciclica g → ErrorO 1 (fun n => f n - g n) → f = g

def UnicidadCorte : Prop :=
  ∀ {u : ℕ → ℝ} {a b : ℕ → ℕ → ℝ} {p q : ℕ},
    Corte u a p → Corte u b q → ∀ i : ℕ, i ≤ p → i ≤ q → a i = b i

def Compatibilidad : Prop :=
  ∀ (u : ℕ → ℕ → ℝ), Mallas u →
    ∃ A : ℕ → ℕ → ℕ → ℝ, ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Corte (u j) (A j) p

end
end ReinasExistencia
