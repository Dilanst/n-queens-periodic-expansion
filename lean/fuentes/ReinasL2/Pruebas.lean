import ReinasL2.EnunciadosPruebas
import ReinasL2.Transferencia
import ReinasL2.Variacion
import ReinasL2.Rango

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section
set_option maxHeartbeats 600000

theorem regularImagen : LeyRegularImagen := by
  intro P hp M hM u hu
  have hi : ‖u‖^2 ≤ 1 := (pow_le_one₀ (norm_nonneg _) hu)
  refine ⟨(accionL2 hp u).1,?_,?_⟩
  · intro x
    exact (cotaPuntual hp hM u x).trans (mul_le_of_le_one_right (by positivity) hi)
  · intro i s t hs ht
    exact (variacionImagen hp hM u i s t hs ht).trans
      (mul_le_of_le_one_right (by positivity) hi)

theorem soloImagen : LeySoloImagen := by
  intro P hp δ hδ
  constructor
  · intro h v _
    exact h _ (accionL2 hp v).1
  · intro h
    apply (equivalencia hp δ).mpr
    apply (rango (operador hp) hδ (seccionesL2 hp).adj).mpr
    intro v hv
    have rep : Representa (imagen P v) (operador hp v) := (seccionesL2 hp).accion v
    obtain ⟨hs,he⟩ := formaIntegral hp rep
    unfold Posicion
    rw [hs,he]
    exact h v hv

theorem regulares : LeyRegulares := by
  intro P hp M hM δ hd
  exact ⟨fun h f hr => h f hr.1, fun h =>
    (soloImagen hp hd).mpr fun v hv => h _ (regularImagen hp hM v hv)⟩

theorem datosRegulares : LeyDatosRegulares := by
  intro P hp M δ hm hd hδ
  rw [datos hp δ, regulares hp hm hδ]
  exact and_iff_right hd

end
end ReinasL2
