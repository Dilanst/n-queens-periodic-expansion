import ReinasL2.EnunciadosPruebas

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

/-- La masa finita S puede quedarse por debajo de la continua hasta ε.
La energía finita puede exceder la continua hasta ε. Las constantes
α, β se eligen antes del ensayo, del error y del tamaño de la malla. -/
def EnsayoFinito (P : Perfil) (M α β : ℝ) : Prop :=
  ∀ f, Regular M f → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℝ, (∫ x, f x * f x ∂tab) ≤ S + ε ∧
      Nonempty (AproximaEnergia α β S (forma P f) ε)

def LeyPorMuestras : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {M α β : ℝ}, ControlH P M → 0 < α → 0 < β →
    EnsayoFinito P M α β →
    DatosL2 P (columnas P) (operador hp) Representa (brechaEnergia α β)

end
end ReinasL2
