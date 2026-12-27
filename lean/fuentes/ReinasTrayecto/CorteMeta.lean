import ReinasTrayecto.Base

namespace ReinasTrayecto
noncomputable section

/-- El corte reserva al menos una fracción b de las filas del tablero. -/
def parada (b : ℝ) (n : ℕ) := n - ⌈b*(n:ℝ)⌉₊

def LeyCorte : Prop :=
  ∀ {b : ℝ}, 0 < b → b < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
    1 ≤ parada b n ∧ parada b n < n ∧
      ∀ t ≤ parada b n, b*(n:ℝ) ≤ ((n-t:ℕ):ℝ)

def LeyExtremos : Prop :=
  ∀ {b : ℝ} {n m : ℕ}, 0 < b → b ≤ 1 → 0 < n → m ≤ n →
    b*(n:ℝ) ≤ (m:ℝ) → |Real.log (m:ℝ) - Real.log (n:ℝ)| ≤ -Real.log b

end
end ReinasTrayecto
