import ReinasEnergia.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


def LeyWallis : Prop :=
  Tendsto restoInicial atTop (𝓝 (Real.log (2*Real.pi)/2))

def LeyStirlingPi : Prop :=
  ∀ J : ℕ, 1 ≤ J → ErrorO (J+1)
    (residuoStirling (cabezaStirling (Real.log (2*Real.pi)/2)) coefStirling J)

end
end ReinasEnergia
