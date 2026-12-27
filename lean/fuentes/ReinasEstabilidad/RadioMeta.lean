import ReinasEnergia.OrigenMeta

namespace ReinasEstabilidad
open ReinasEnergia Finset
noncomputable section

/-- Una misma cota para las sumas parciales con signo en un solo punto r.
La identidad con la suma infinita en la malla no exige su sumabilidad. -/
def RadioUniforme (u : CampoRaiz) : Prop :=
  ∃ (r M : ℝ) (N : ℕ), 0 < r ∧ 0 ≤ M ∧ ∀ n ≥ N, 0 < n →
    (∀ k : ℕ, |∑ j ∈ range k, u.coef j n * r^j| ≤ M) ∧
    u.valor n = ∑' j, u.coef j n * (1/(n:ℝ))^j

def LeyRadio : Prop := ∀ {u : CampoRaiz}, RadioUniforme u → SumaAcotada u

end
end ReinasEstabilidad
