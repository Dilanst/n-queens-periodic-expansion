import ReinasTramo

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n : ℕ}

/-- Se conserva el potencial de la raíz incluso si el tiempo es cero. -/
def P (J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : ℝ :=
  pot (para (procesoFisico Λlazos m J n) b ρ) π (t,z)

def fila (J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) : ℝ :=
  ∑ k ∈ columnas π t h z, Real.exp (P J m b ρ π (t+1) (coloca π t h z k) - P J m b ρ π t z)

/-- Estimación directa a un único orden de truncación. -/
def FilaCuarta (J : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        |fila J m b ρ π t h z - 1| ≤ C / (n:ℝ)^4

/-- Estimación bilateral para las terminaciones de la máscara del corte. -/
def LlegaTres (J : ℕ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧
        LlegadaFisica Λlazos J m b ρ α M (fun n => C / (n:ℝ)^3)

end
end ReinasTasas
