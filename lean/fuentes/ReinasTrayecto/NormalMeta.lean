import ReinasTrayecto.Arbol
import ReinasTrayecto.ProcesoMeta

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical

/-- Los pesos de las rutas paradas son no negativos. Cada nodo conserva su masa
al pasar al nivel siguiente, incluidos los nodos que ya se detuvieron. -/
def LeyNormal : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
    ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n →
    ∀ a ∈ tramoReal π ((para X b ρ).F π) t,
      0 ≤ probRuta π (rutaPeso X π) a ∧
      (t < parada b n →
        (∑ y ∈ hijosReales π ((para X b ρ).F π) t a, probRuta π (rutaPeso X π) y) =
          probRuta π (rutaPeso X π) a)

end
end ReinasTrayecto
