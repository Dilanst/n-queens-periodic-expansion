import ReinasTaylor.EnunciadosCentro
import ReinasTaylor.Red

namespace ReinasTaylor
open ReinasExistencia Finset

/-- Al desplazar el punto de evaluación un paso, la convolución de Euler
conserva los pesos y añade una unidad solo en grado uno. -/
theorem salto : LeySalto := by
  intro p n w hw hp hn F x
  have coef (s : ℕ) (hs : s ≤ p) :
      (∑ j ∈ range (s+1), w j / (Nat.factorial (s-j):ℝ)) = agrega w s := by
    cases s with
    | zero => simp [agrega]
    | succ k =>
      have convEuler : (∑ j ∈ range (k+1), w j / (Nat.factorial (k+1-j):ℝ)) =
          if k = 0 then 1 else 0 := by
        rw [← hw k (by omega)]
        refine sum_congr rfl ?_
        intro j hj
        have hj' := mem_range.mp hj
        rw [show k+1-j = k-j+1 by omega]
      rw [sum_range_succ, convEuler, add_comm]
      simp [agrega]
  rw [reagrupar p n F w x 1 hn, ← ultimo p n w (fun j => F j x) hp]
  unfold aplica
  refine sum_congr rfl ?_
  intro s hs
  simp only [extremo, one_pow, mul_one, coef s (Nat.le_of_lt_succ (mem_range.mp hs))]

end ReinasTaylor
