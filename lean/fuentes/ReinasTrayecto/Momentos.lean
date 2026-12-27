import ReinasTrayecto.CentroMeta

namespace ReinasTrayecto
open Finset

variable {r : ℕ} {U : Fin r → Fin r → ℝ}

/-- El producto con la fila i recupera el coeficiente i de la combinación de filas. -/
theorem recuperaCoeficiente (hu : ∀ i j, (∑ k, U i k * U j k) = delta i j)
    (a : Fin r → ℝ) (i : Fin r) :
    (∑ k, (∑ j, a j * U j k) * U i k) = a i := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hu]
  simp [delta, mul_ite]

theorem cuadradosFila (hu : ∀ i j, (∑ k, U i k * U j k) = delta i j)
    (a : Fin r → ℝ) :
    (∑ k, (∑ j, a j * U j k)^2) = ∑ i, (a i)^2 := by
  calc
    _ = ∑ k, ∑ i, a i * ((∑ j, a j * U j k) * U i k) := by
      refine sum_congr rfl ?_
      intro k _
      rw [pow_two, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, recuperaCoeficiente hu a, pow_two]

theorem momentos : LeyMomentos := by
  intro r W x h
  obtain ⟨U, hu, hn, hw⟩ := h
  let A := fun i j => W i j - delta i j
  have ha (i k : Fin r) : (∑ j, A i j * U j k) = (x k - 1) * U i k := by
    simp only [A, sub_mul, sum_sub_distrib, hw]
    simp [delta, ite_mul]
  have total (f : Fin r → ℝ) : (∑ k, f k) = ∑ i, ∑ k, f k * (U i k)^2 := by
    rw [sum_comm]
    simp only [← mul_sum, hn, mul_one]
  constructor
  · rw [total (fun k => x k - 1)]
    refine sum_congr rfl ?_
    intro i _
    have hd : A i i = W i i - 1 := by simp [A, delta]
    simpa only [ha, mul_assoc, ← pow_two, hd] using recuperaCoeficiente hu (A i) i
  · rw [total (fun k => (x k - 1)^2)]
    refine sum_congr rfl ?_
    intro i _
    simpa only [ha, mul_pow] using cuadradosFila hu (A i)

end ReinasTrayecto
