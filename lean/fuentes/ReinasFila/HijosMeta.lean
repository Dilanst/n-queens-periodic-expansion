import ReinasFila.BaseMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Se conservan los órdenes y sus masas. No hace falta suponer que las
masas en una vista son independientes de las filas aún ocultas. -/
def LeyDesintegra : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (hn : t < n) (v : Vista n), v.1.1 = t → radioVista D v < ρ →
    ∀ f : Vista n → ℝ, carga X b ρ t v f =
      ∑ π : OrdenFila n, origenFila X b ρ t v π * fila X π t v.1.2 f (π ⟨t,hn⟩)

end
end ReinasFila
