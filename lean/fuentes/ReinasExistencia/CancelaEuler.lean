import ReinasExistencia.EnunciadosEuler
import ReinasExistencia.Diagonal
import Mathlib.Algebra.BigOperators.Field

namespace ReinasExistencia
open ReinasAnaliticas Finset

/-- Al dividir por n, la suma de las celdas ponderadas tiene exactamente
la forma triangular. Los pesos anulan las diagonales de grado positivo. -/
theorem cancelaEuler : LeyCancelaEuler := by
  intro p n w hw hn F
  let A : ℕ → ℕ → ℕ → ℝ := fun j k _ =>
    w (j-1) * F (j+k) / (Nat.factorial (k+1):ℝ)
  have filaEuler (j : ℕ) :
      sumaMalla (A (j+1)) (p-j) n = w j * celda p n j F := by
    unfold sumaMalla celda
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [A, Nat.add_sub_cancel, show j+1+k = j+k+1 by omega, mul_div_assoc]
  have tri : aplica p n w (fun j => celda p n j F) / n = Triangulo A (p+1) n := by
    unfold aplica Triangulo
    rw [Finset.sum_div, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [filaEuler, pow_succ, div_div]
  have diag (s : ℕ) (hs : s ≤ p) :
      Diagonal A (s+1) n = (if s = 0 then 1 else 0) * F (s+1) := by
    unfold Diagonal
    rw [← hw s hs, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [A, Nat.add_sub_cancel, show j+1+(s-j) = s+1 by omega]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_left_inj' hn'.ne').mp
  rw [tri, identidadDiagonal]
  unfold parcial
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos p))]
  · simp [diag 0 (Nat.zero_le p)]
  · intro s hs hs0
    rw [diag s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)), if_neg hs0, zero_mul, zero_div]

end ReinasExistencia
