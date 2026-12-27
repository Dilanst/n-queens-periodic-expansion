import ReinasMomentos.Clases

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad ReinasOperador Filter
noncomputable section

/-- Basta un único orden de transferencia. Para la existencia del segundo
coeficiente la fila dos necesita sólo un límite ordinario. -/
def LeyLimiteDos : Prop :=
  ∀ {R : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x y : ℝ},
    ErrorO 3 (fun n => R n - parcial u 2 n) → Plano (u 1) x →
    Tendsto (u 2) atTop (nhds y) →
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (R n - x/n)) atTop (nhds y)

/-- Una vez transferido el segundo orden, la cota cúbica equivale al
control cuadrático de la primera fila si la segunda tiene error O(1/n). -/
def LeyEquivaleDos : Prop :=
  ∀ {R : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x y : ℝ},
    ErrorO 3 (fun n => R n - parcial u 2 n) → ErrorO 1 (fun n => u 2 n - y) →
    (ErrorO 3 (fun n => R n - (x / n + y / (n:ℝ)^2)) ↔ ErrorO 2 (fun n => u 1 n - x))

/-- Los únicos límites desagregados requeridos son los de coste uno y dos.
La recuperación del límite no usa ningún corte. Para la tasa basta un
corte de grado uno de la primera fila. -/
def LeyDosPorPartes : Prop :=
  ∀ {R : ℕ → ℝ} {a B : ℕ → ℕ → ℝ} {d₀ d₁ τ₂ τ₃ : ℝ},
    ErrorO 3 (fun n => R n - parcial (junta a B) 2 n) →
    Plano (a 1) d₀ → Plano (fun n => (n:ℝ)^1 * B 1 n) τ₂ →
    Plano (a 2) d₁ → Plano (fun n => (n:ℝ)^2 * B 2 n) τ₃ →
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (R n - (d₀+τ₂)/n)) atTop (nhds (d₁+τ₃)) ∧
    (∀ c, Corte (junta a B 1) c 1 →
      ErrorO 3 (fun n => R n - ((d₀+τ₂) / n + (d₁+τ₃) / (n:ℝ)^2)))

end
end ReinasMomentos
