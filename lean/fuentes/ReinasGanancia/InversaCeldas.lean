import ReinasGanancia.EnunciadosInversaCeldas
import ReinasGanancia.InversaMalla
import ReinasTaylor.Integrar

namespace ReinasGanancia
open ReinasTaylor Finset

theorem cuadraturaInv : LeyCuadraturaInv := by
  intro ι _ _ v q h L B r hh ht hl hb datos
  obtain ⟨malas, m, s, z, hm, eq, hz, hmal, hreg⟩ := datos
  have celda (i : ι) :
      |v i - s i| ≤ 2*h*L + (if i ∈ malas then 2*B else 0) := by
    by_cases hi : i ∈ malas
    · rw [if_pos hi, sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      obtain ⟨h1, h2⟩ := hmal i hi
      linarith only [h1, h2, mul_nonneg hh.le hl]
    · obtain ⟨g, t, hmt, hvi, hs, hg⟩ := hreg i hi
      rw [if_neg hi, add_zero, hvi]
      apply intCota (intResta (intConstante (g t)) hs)
      intro u hu
      have dist : |t-u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [hmt.1, hmt.2, hu.1, hu.2]
      exact (hg u hu t hmt).trans (mul_le_of_le_one_right (by positivity) dist)
  have fibras : |(∑ i, v i) - (∑ i, s i)| ≤ 12*L + (malas.card:ℝ)*(2*B) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, |v i - s i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (2*h*L + (if i ∈ malas then 2*B else 0)) :=
        sum_le_sum (fun i _ => celda i)
      _ = (Fintype.card ι:ℝ) * (2*h*L) + (malas.card:ℝ) * (2*B) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [filter_mem_eq_inter]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ht hl]
  have omitidas : |∑ j, z j| ≤ (m:ℝ)*B := by
    calc
      _ ≤ ∑ j, |z j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, B := sum_le_sum (fun j _ => hz j)
      _ = _ := by simp
  rw [eq, ← mul_sub, abs_mul, abs_of_pos hh, mul_comm (12*L + 2*r*B)]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [← sub_sub, sub_eq_add_neg _ (∑ j, z j)]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith only [fibras, omitidas, mul_le_mul_of_nonneg_right hm hb,
    mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hb]

theorem mallaCeldas : LeyMallaCeldas := by
  intro ι α E _ _ _ _ N R e h M L B r hs hh ht hm hl hb hr hj hcel
  exact muestreoInv N e hs hh ht hm (by positivity) hj
    (fun i j => cuadraturaInv hh ht hl hb (hcel i j))

end ReinasGanancia
