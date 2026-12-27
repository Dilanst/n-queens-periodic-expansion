import ReinasEquilibrio

namespace ReinasEstabilidad
open Finset ReinasAnaliticas ReinasExistencia ReinasGanancia ReinasEnergia ReinasOperador
noncomputable section

/-- Cada orden positivo tiene su propio umbral. La torre de coste cero
queda fuera del argumento de Stirling. -/
def TorresHomogeneas (T : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ m : ℕ, ∀ n ≥ m, 0 < n → T j n = t j / (n:ℝ)^j

/-- Estimación que debe justificarse para las torres extraídas de los
diagramas. En esta hipótesis sólo figuran las sumas físicas de las torres. -/
def RestoTorres (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (fun n =>
    (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - principalExacto n -
      ∑ i ∈ range k, T (i+1) n)

def RaizInicial (D : OrdenMotor) (P det : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
    (D k n).p = inicial P det B T k n

/-- La condición conjunta que emplea la transferencia del predictor. -/
def NormalizacionRaiz (D : OrdenMotor) (P det : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
    (D k n).p = inicial P det B T k n ∧
    ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)

def LeyTorresStirling : Prop :=
  ∀ {T t}, TorresHomogeneas T t →
    (RestoTorres T ↔ ∀ j, 1 ≤ j → t j = coefStirling j)

def LeyNormalizacionRaiz : Prop :=
  ∀ {D P det B T t}, RaizInicial D P det B T →
    TorresHomogeneas T t → RestoTorres T → NormalizacionRaiz D P det B T

end
end ReinasEstabilidad
