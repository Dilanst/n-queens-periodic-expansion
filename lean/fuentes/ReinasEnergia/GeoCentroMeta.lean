import ReinasOperador.Paridad
import ReinasOperador.Cruces

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Las dos coordenadas cartesianas de un cruce activo de etiquetas de
malla son centros de celdas, incluida la intersección D con A. -/
def LeyGeoCentro : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {x y : Linea},
    LineaDiscreta n x → LineaDiscreta n y → y.2 ∈ activo x y.1 →
    ∃ i j : Fin n, puntoX (recta x y.1) y.2 = ((i.val:ℝ) + 1/2) / n ∧
      puntoY (recta x y.1) y.2 = ((j.val:ℝ) + 1/2) / n

end
end ReinasEnergia
