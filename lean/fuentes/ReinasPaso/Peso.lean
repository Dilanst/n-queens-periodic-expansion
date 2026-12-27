import ReinasPaso.PesoMeta

namespace ReinasPaso
open Finset
noncomputable section

/-- Al sumar los errores locales de A, los incrementos se cancelan.
La comparación de P con A se aplica una vez, en los extremos. -/
theorem pesoTel : LeyPesoTel := by
  intro n k q A P C B hn hk hC hB hq
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hs : |∑ t ∈ range k, (A (t+1) - A t - Real.log (q t))| ≤ C := by
    calc
      _ ≤ ∑ t ∈ range k, |A (t+1) - A t - Real.log (q t)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range k, C / (n:ℝ) :=
        sum_le_sum (fun t ht => (hq t (mem_range.mp ht)).2)
      _ = (k:ℝ) * (C / (n:ℝ)) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ (n:ℝ) * (C / (n:ℝ)) := mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = C := mul_div_cancel₀ _ hn'.ne'
  rw [sum_sub_distrib,sum_range_sub] at hs
  have he : Real.exp (∑ t ∈ range k, Real.log (q t)) = ∏ t ∈ range k, q t := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun t ht => Real.exp_log (hq t (mem_range.mp ht)).1)
  rw [← he,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · linarith only [(abs_le.mp hs).1,(abs_le.mp hB).1]
  · linarith only [(abs_le.mp hs).2,(abs_le.mp hB).2]

end
end ReinasPaso
