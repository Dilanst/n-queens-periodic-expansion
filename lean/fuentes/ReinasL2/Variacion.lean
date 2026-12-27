import ReinasL2.EnunciadosVariacion
import ReinasL2.Clases
import ReinasL2.Medible
import ReinasOperador.HilbertIntegral
import ReinasOperador.Pares

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
set_option maxHeartbeats 650000

theorem variacionColumnas : LeyVariacionColumnas := by
  letI : IsFiniteMeasure tab := finita
  intro P hp M hc i s t hs ht
  have hf := filaCon medibleH hp
  have hi := integrableCon (filaCon medibleH) hp
  have hd := resta _ _ _ _ (hf (i,t)) (hf (i,s))
  obtain ⟨hi2, he⟩ := integralClase hd hd
  rw [innerₗ_apply, real_inner_self_eq_norm_sq] at he
  let d := fun y => Hfis P y (i,t) - Hfis P y (i,s)
  have hl : (∫ y, |d y| ∂tab) ≤ 390 * M * |t-s| :=
    saltoIntegralCon saltoH tab hi hc masaTab.2 i s t hs ht
  have hb (y : Linea) : |d y| ≤ 2*M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hc.2.1 y (i,t)) (hc.2.1 y (i,s)))
  calc
    _ = ∫ y, d y * d y ∂tab := he
    _ ≤ ∫ y, 2*M * |d y| ∂tab := by
      apply integral_mono hi2 (((hi (i,t)).sub (hi (i,s))).abs.const_mul (2*M))
      intro y
      change d y * d y ≤ 2*M * |d y|
      rw [← pow_two, ← sq_abs (d y), pow_two]
      exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
    _ = 2*M * (∫ y, |d y| ∂tab) := integral_const_mul _ _
    _ ≤ 2*M * (390 * M * |t-s|) :=
      mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) hc.1)
    _ = 780 * M^2 * |t-s| := by ring

theorem variacionImagen : LeyVariacionImagen := by
  intro P hp M hc v i s t hs ht
  have hl : |imagen P v (i,t) - imagen P v (i,s)| ≤
      ‖columnas P (i,t) - columnas P (i,s)‖ * ‖v‖ := by
    rw [imagen, imagen, ← LinearMap.sub_apply, ← map_sub, innerₗ_apply]
    exact abs_real_inner_le_norm (columnas P (i,t) - columnas P (i,s)) v
  apply (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (variacionColumnas hp hc i s t hs ht) (sq_nonneg _)

end ReinasL2
