import ReinasL2.EnunciadosMuestras
import ReinasL2.Pruebas

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory

theorem porMuestras : LeyPorMuestras := by
  intro P hp M α β hm ha hb h
  have hδ := brechaPos ha hb
  have hd : brechaEnergia α β ≤ 1 := min_le_left _ _
  apply (datosRegulares hp hm hδ hd).mpr
  intro f hf
  by_contra! bad
  let ε := (brechaEnergia α β * (∫ x, f x * f x ∂tab) - forma P f) / 3
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨S,hs,⟨x⟩⟩ := h f hf ε he
  have lower := mul_le_mul_of_nonneg_left hs hδ.le
  have upper := energiaPaso ha hb x
  have hδε := mul_le_of_le_one_left he.le hd
  unfold ε at lower upper hδε
  linarith only [bad,lower,upper,hδε]

end ReinasL2
