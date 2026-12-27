import ReinasNewton.CongeladaMeta
import ReinasNewton.ProductoMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

/-- Recurrencia de orden fijo. El operador de Gram se congela siempre en Y 0. -/
def ramaFija (Y : ℕ → Indice n → ℝ) : ℕ → Indice n → ℝ
  | 0 => 0
  | r + 1 => fun i => (Y 1 i - Y 0 i) -
      resolvente (Y 0) (fun j => taylorExp (r+1) (ramaFija Y r j) - 1 - ramaFija Y r j) i

def LeyInicioFijo : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ Y : ℕ → Indice n → ℝ, ramaFija Y 1 = Y 1 - Y 0

def LeySerieFija : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F → ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 128 ≤ N ∧
    ∀ n ≥ N, ∀ Y, Trayecto F n Y → ∀ x : Tabla n, Exacta x → x.r = x.c →
    ∀ i, |(levanta x i - Y 0 i) - ramaFija Y r i| ≤ C/(n:ℝ)^(2*(r+1))

end
end ReinasNewton
