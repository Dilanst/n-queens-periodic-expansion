import ReinasFila.RestoMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem divide : LeyDivide := by
  intro n D π t z
  refine ⟨?_, ?_, ?_⟩
  · unfold totalTC comun sinMargen
    exact add_assoc _ _ _
  · unfold marginal errorPart
    exact sum_nonneg (fun _ _ => abs_nonneg _)
  · unfold sinMargen
    apply add_nonneg
    · unfold parcela errorPart
      exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
    · exact (picoLe.mp (le_refl (pico (lineas n) (congelada D π t z)))).1

theorem numeroSignos : LeyNumeroSignos := by
  intro n D
  simp [Fintype.card_fun]

end
end ReinasFila

#print axioms ReinasFila.divide
#print axioms ReinasFila.numeroSignos
