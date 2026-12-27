import ReinasTrayecto.EspectroMeta

namespace ReinasTrayecto
open Finset
noncomputable section
open scoped Classical

theorem logEscalar : LeyLogEscalar := by
  intro x c hc hcx
  have hx : 0 < x := hc.trans_le hcx
  refine ⟨sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx), ?_⟩
  calc
    _ ≤ (x - 1) - (1 - x⁻¹) := sub_le_sub le_rfl (Real.one_sub_inv_le_log_of_pos hx)
    _ = (x - 1)^2 / x := by
      rw [eq_div_iff hx.ne', sub_mul, sub_mul (1 : ℝ) x⁻¹, inv_mul_cancel₀ hx.ne']
      ring
    _ ≤ (x - 1)^2 / c := div_le_div_of_nonneg_left (sq_nonneg _) hc hcx

theorem logEspectro : LeyLogEspectro := by
  intro r x c H hc _ hx htr hq
  have he (i : Fin r) := logEscalar hc (hx i)
  have lo : 0 ≤ ∑ i, ((x i - 1) - Real.log (x i)) := sum_nonneg fun i _ => (he i).1
  have hi := sum_le_sum (s := univ) (fun i _ => (he i).2)
  rw [sum_sub_distrib, htr] at lo hi
  rw [← sum_div] at hi
  have h := hi.trans (div_le_div_of_nonneg_right hq hc.le)
  rw [Real.log_prod univ x (fun i _ => (hc.trans_le (hx i)).ne')]
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [lo, h]⟩

end
end ReinasTrayecto
