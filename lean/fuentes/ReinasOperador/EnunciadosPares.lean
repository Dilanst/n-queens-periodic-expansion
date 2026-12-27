import ReinasOperador.EnunciadosBanda

namespace ReinasOperador
open Set ReinasTaylor

def LeyCambia : Prop :=
  ∀ i j u v, (v ∈ activo (i,u) j ↔ u ∈ activo (j,v) i)

def LeyMisma : Prop :=
  ∀ {P M}, ControlH P M → ∀ x j s t, s ∈ activo x j → t ∈ activo x j →
    |Hfis P x (j,t) - Hfis P x (j,s)| ≤ M * |t-s|

end ReinasOperador
