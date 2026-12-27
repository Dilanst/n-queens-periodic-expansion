import ReinasDiscrepancia.HistoriaMeta
import ReinasDiscrepancia.FibrasMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

/-- La función puede incorporar pesos de la historia, indicadores de parada,
y el pago esperado del hijo dada la fila i. -/
def Revelado (t : ℕ) (G : OrdenFila n → Fin n → ℝ) :=
  ∀ π σ : OrdenFila n, (∀ s : Fin n, s.val < t → π s = σ s) → ∀ i, G π i = G σ i

def LeySiguienteTC : Prop :=
  ∀ {n t : ℕ} (ht : t < n) (G : OrdenFila n → Fin n → ℝ), Revelado t G →
    ((n-t:ℕ):ℝ) * (∑ π, G π (π ⟨t,ht⟩)) =
    ∑ π, ∑ i ∈ (filasRuta π t)ᶜ, G π i

def LeySiguienteObservada : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (z : Posicion n) (ht : t < n)
    (G : OrdenFila n → Fin n → ℝ) (w : ℝ → ℝ), Revelado t G →
    ((n-t:ℕ):ℝ) * (∑ π, w (totalTC D π t z) * G π (π ⟨t,ht⟩)) =
    ∑ π, w (totalTC D π t z) * ∑ i ∈ (filasRuta π t)ᶜ, G π i
end
end ReinasDiscrepancia
