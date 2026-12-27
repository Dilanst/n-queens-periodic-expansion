import ReinasOperador.EnunciadosRaiz
import ReinasTaylor.Integrar
import ReinasTaylor.Primitiva
import ReinasTaylor.DerivaInv
import ReinasTaylor.Producto
import ReinasTaylor.Trazas
import ReinasExistencia.Log

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


def cabezaStirling (a : ℝ) (n : ℕ) := Real.log n / 2 + a

def restoInicial (n : ℕ) : ℝ :=
  (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - Real.log n / 2

/-- Los órdenes comparten una sola constante y una sola sucesión. -/
def LeyStirling : Prop :=
  ∃ (a : ℝ) (γ : ℕ → ℝ), Tendsto restoInicial atTop (𝓝 a) ∧
    ∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (residuoStirling (cabezaStirling a) γ J)

/-- Si se conoce la constante del límite a primer orden, se obtiene sin
otra hipótesis la expansión completa con la misma constante. -/
def LeyStirlingCon : Prop :=
  ∀ a : ℝ, Tendsto restoInicial atTop (𝓝 a) →
    ∃ γ : ℕ → ℝ, ∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (residuoStirling (cabezaStirling a) γ J)

end
end ReinasEnergia
