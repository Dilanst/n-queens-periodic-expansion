import ReinasConjunto.CierreC2Meta
import ReinasEquilibrio.Base

namespace ReinasPuente

/-- La raíz de Poisson coincide con todo tablero exacto de la
parametrización logarítmica, incluidas sus líneas oblicuas vivas. -/
def LeyTablaDeExacta : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ x : ReinasEquilibrio.Tabla n,
    ReinasEquilibrio.Exacta x → ∀ i j : Fin n,
    ReinasConjunto.tablaRaiz n i j = ReinasEquilibrio.p x i j

end ReinasPuente
