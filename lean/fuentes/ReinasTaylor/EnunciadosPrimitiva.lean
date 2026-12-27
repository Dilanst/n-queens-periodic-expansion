import ReinasTaylor.Base
namespace ReinasTaylor
open Set

/-- Una primitiva por pieza. No exige prolongar fuera del intervalo. -/
def LeyPrimitiva : Prop :=
  ∀ {a b L : ℝ} {f : ℝ → ℝ}, a ≤ b → 0 ≤ L → Lip a b L f →
    ∃ G : ℝ → ℝ, G a = 0 ∧ Deriva a b G f

end ReinasTaylor
