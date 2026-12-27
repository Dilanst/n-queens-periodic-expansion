import ReinasEquilibrio.GeometriaMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- El costo del mínimo acota los promedios sin fijar la escala axial. -/
def LeyPresupuesto : Prop :=
  LeyHueco → ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Minimo x →
    -5*(n:ℝ) ≤ (∑ i, x.r i) + (∑ j, x.c j) ∧
    -1500*(n:ℝ) ≤ ∑ k, x.d k ∧ -1500*(n:ℝ) ≤ ∑ k, x.a k

def LeyCara : Prop := LeyHueco → LeyInterior

end
end ReinasEquilibrio

