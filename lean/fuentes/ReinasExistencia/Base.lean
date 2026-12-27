import ReinasAnaliticas.Unicidad

namespace ReinasExistencia
open ReinasAnaliticas
noncomputable section

def ErrorO (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, N ≤ n → 0 < n → |f n| ≤ C / (n:ℝ)^k

def Ciclica (f : ℕ → ℝ) : Prop := ∃ p : ℕ, 0 < p ∧ Periodo f p

def sumaMalla (a : ℕ → ℕ → ℝ) (p n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p+1), a i n / (n:ℝ)^i

def Corte (u : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (p : ℕ) : Prop :=
  (∀ i, i ≤ p → Ciclica (a i)) ∧ ErrorO (p+1) (fun n => u n - sumaMalla a p n)

def Mallas (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, ∃ a, Corte (u j) a p

def Diagonal (A : ℕ → ℕ → ℕ → ℝ) (s n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s, A (i+1) (s-1-i) n

def Transferencia (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (fun n => R n - parcial u k n)

end
end ReinasExistencia
