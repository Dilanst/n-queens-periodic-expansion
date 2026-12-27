import ReinasPaso.Base
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


def LeyPasaDos : Prop :=
  ∀ {D : OrdenMotor} {J : ℕ}, ViaDos D J →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
    ErrorO 3 (fun n => Real.log (Q n) - (D J n).p)

def LeyUneDos : Prop :=
  ∀ {D : OrdenMotor} {J : ℕ} {ℓ : ℕ → ℝ} {u : ℕ → ℕ → ℝ}, ViaDos D J →
    RaizDos (fun n => (D J n).p) ℓ u → TransferidaDos ℓ u

def ConcluyeDos (ℓ : ℕ → ℝ) (x y : ℝ) : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
  Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 * (residuoLog Q ℓ n - x/n))
    Filter.atTop (nhds y)

def LeyExtrae : Prop :=
  ∀ {ℓ : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x y : ℝ}, TransferidaDos ℓ u →
    Plano (u 1) x → Filter.Tendsto (u 2) Filter.atTop (nhds y) → ConcluyeDos ℓ x y

end
end ReinasPaso
