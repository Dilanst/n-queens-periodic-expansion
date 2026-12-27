import ReinasConjunto.CierreC2Meta

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

/-- Los dos únicos controles locales de la máscara. El exponente y las
constantes no dependen del orden de los diagramas. -/
def CampoResidual : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ K ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ →
        let L := vivas π t z
        let q := masaPoisson n L
        (∀ i j : Fin n, cuatro i j ⊆ L → |q (cuatro i j)| ≤ K / ((n - t : ℕ) : ℝ)) ∧
          ∀ i j, |matrizCampo n L q i j| ≤ K / ((n - t : ℕ) : ℝ)

def LeyCotaLazosDesdeCampo : Prop := CampoResidual → LeyCotaLazos Λlazos
end
end ReinasPuente
