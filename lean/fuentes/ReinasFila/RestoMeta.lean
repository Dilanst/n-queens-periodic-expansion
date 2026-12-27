import ReinasFila.BaseMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n : ℕ}

/-- Toda la discrepancia que queda al separar el término marginal. -/
def sinMargen (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : ℝ :=
  (∑ T, parcela D π t z T) + pico (lineas n) (congelada D π t z)

def LeyDivide : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    totalTC D π t z = marginal D π t z + sinMargen D π t z ∧
      0 ≤ marginal D π t z ∧ 0 ≤ sinMargen D π t z

def LeyNumeroSignos : Prop :=
  ∀ {n : ℕ} (D : DatosTC n), Fintype.card (Bool × Fin D.p → Bool) = 2 ^ (2 * D.p)

end
end ReinasFila
