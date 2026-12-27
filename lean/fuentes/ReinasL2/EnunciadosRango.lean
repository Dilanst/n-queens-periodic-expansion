import ReinasOperador.EnunciadosHilbert

namespace ReinasL2
open ReinasOperador
noncomputable section

def Posicion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (δ : ℝ) (u : E) : Prop :=
  δ * ‖u‖^2 ≤ innerₗ E (u + K u) u

def LeyRadial : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (δ : ℝ),
    (∀ v, ‖v‖ ≤ 1 → Posicion K δ (K v)) → ∀ v, Posicion K δ (K v)

/-- La imagen puede no ser cerrada. Se proyecta sobre su clausura. -/
def LeyRango : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) {δ : ℝ}, δ ≤ 1 →
    (∀ u v, innerₗ E (K u) v = innerₗ E u (K v)) →
    ((∀ u, Posicion K δ u) ↔ ∀ v, ‖v‖ ≤ 1 → Posicion K δ (K v))

end
end ReinasL2
