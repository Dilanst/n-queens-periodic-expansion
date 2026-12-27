import ReinasLimites
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Una sola profundidad, que se elige antes de n. -/
def RaizDos (p ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ErrorO 3 (fun n => p n - ℓ n - parcial u 2 n)

def TransferidaDos (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
    ErrorO 3 (fun n => residuoLog Q ℓ n - parcial u 2 n)

def CortaDos (D : OrdenMotor) (J : ℕ) (C A c : ℝ) (b : ℕ → ℝ) (N : ℕ) : Prop :=
  0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧
  (∀ ε : ℝ, 0 < ε → ∃ N' : ℕ, ∀ n ≥ N', b n ≤ ε * (n:ℝ)) ∧
  ∀ n ≥ N, 0 < n →
    OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
    ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
      let r := (D J n).ruta i
      1 ≤ r.T ∧ r.T < n ∧
      (∀ t < r.T, ∀ j ∈ r.s t, 0 < fila r t j ∧
        |Real.log (fila r t j)| ≤ C/(n:ℝ)^4) ∧
      PrefijosBuenos r (C/(n:ℝ)^3) ∧
      ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (b n)

def ViaDos (D : OrdenMotor) (J : ℕ) :=
  ∃ (C A c : ℝ) (b : ℕ → ℝ) (N : ℕ), CortaDos D J C A c b N

end
end ReinasPaso
