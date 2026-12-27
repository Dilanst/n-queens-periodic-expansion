import ReinasCoste.PuenteMeta
import ReinasComparacion.Corolario

/-!
# Prueba: el puente de cor:second

Si `R − (a/n + b/n²)` es `ErrorO 3`, el resto por n² está acotado por C/n y tiende a cero, que es la
hipótesis de `ReinasComparacion.corolario`.
-/

namespace ReinasCoste

open Filter Topology ReinasExistencia

/-- De `ErrorO 3` del resto a n² (R n − a/n − b/n²) → 0. -/
theorem pt_limiteResto (R : ℕ → ℝ) (a b : ℝ)
    (h : ErrorO 3 (fun n => R n - (a / n + b / (n : ℝ) ^ 2))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (R n - a / n - b / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, N, _, hN⟩ := h
  have hb : Tendsto (fun n : ℕ => C * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x := C)).mul tendsto_one_div_atTop_nhds_zero_nat
    rwa [mul_zero] at t
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right N 1) hn)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hpos
  have hcota : |R n - (a / n + b / (n : ℝ) ^ 2)| ≤ C / (n : ℝ) ^ 3 :=
    hN n (le_trans (le_max_left N 1) hn) hn1
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hpos,
    show R n - a / n - b / (n : ℝ) ^ 2 = R n - (a / n + b / (n : ℝ) ^ 2) by ring]
  calc (n : ℝ) ^ 2 * |R n - (a / n + b / (n : ℝ) ^ 2)| ≤ (n : ℝ) ^ 2 * (C / (n : ℝ) ^ 3) := by
        gcongr
    _ = C * (1 / (n : ℝ)) := by
        field_simp
        ring

/-- cor:second desde la forma `ErrorO 3` en que concluye `LeyCoeficientesPredictor`. -/
theorem puenteCorolario : LeyPuenteCorolario := by
  intro R a b cerr he hR
  exact ReinasComparacion.corolario R a b cerr (pt_limiteResto R a b he) hR

end ReinasCoste
