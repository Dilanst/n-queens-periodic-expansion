import ReinasTrayecto.ObjetivoMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem objetivoAcotado : LeyObjetivo := by
  intro D x y hy hyx hx
  have hx0 := hy.trans hyx
  have hy1 := hyx.trans hx
  have h2 : x+y ≤ 3 := by linarith
  have h3 : x^2+x*y+y^2 ≤ 3 := by
    have a := mul_le_of_le_one_left hx0 hx
    have b := mul_le_of_le_one_left hy hx
    have c := mul_le_of_le_one_left hy hy1
    nlinarith only [a,b,c,hx,hy1]
  constructor
  · intro i
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (D.sup i)) hx]
  calc
    _ ≤ ∑ i, 3*(x-y)*D.l i := by
      apply sum_le_sum
      intro i _
      have h0 := D.inf i
      have hv := sub_nonneg.mpr (D.sup i)
      have ht := sub_nonneg.mpr hyx
      have he : objetivo D x i - objetivo D y i =
          (x-y)*((x+y)*D.u i + (x^2+x*y+y^2)*(D.l i-D.u i)) := by
        unfold objetivo
        ring
      rw [he,abs_of_nonneg (by positivity),mul_comm (3:ℝ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht
      linarith only [mul_le_mul_of_nonneg_right h2 h0,mul_le_mul_of_nonneg_right h3 hv]
    _ = 3*(x-y) * ∑ i, D.l i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hyx)) D.total

theorem pasoObjetivo : LeyPasoObjetivo := by
  intro D n t ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : 0 ≤ fraccion n (t+1) := by unfold fraccion; positivity
  have h1 : fraccion n t ≤ 1 := by
    exact (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le n t)
  have he : fraccion n t - fraccion n (t+1) = 1 / (n:ℝ) := by
    unfold fraccion
    rw [←sub_div, Nat.cast_sub (by omega : t ≤ n),Nat.cast_sub ht,Nat.cast_succ]
    ring
  have hh : fraccion n (t+1) ≤ fraccion n t := sub_nonneg.mp (by rw [he];positivity)
  exact (objetivoAcotado D h0 hh h1).2.trans (by rw [he]; exact le_of_eq (by ring))

end
end ReinasTrayecto
