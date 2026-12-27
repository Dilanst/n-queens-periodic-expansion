import ReinasExistencia.EnunciadosEuler

namespace ReinasExistencia
open Finset

/-- El coeficiente del nuevo peso es 1/1!, así que basta restar la
convolución de los pesos anteriores sin alterar los órdenes ya fijados. -/
theorem pesosEuler : LeyPesosEuler := by
  intro p
  induction p with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    intro s hs
    have h : s = 0 := Nat.eq_zero_of_le_zero hs
    subst s
    simp
  | succ p ih =>
    obtain ⟨w, hw⟩ := ih
    let S := ∑ j ∈ range (p+1), w j / (Nat.factorial (p+1-j+1) : ℝ)
    let v : ℕ → ℝ := fun j => if j = p+1 then -S else w j
    have previos (s t : ℕ) (ht : t ≤ p+1) :
        (∑ j ∈ range t, v j / (Nat.factorial (s-j+1) : ℝ)) =
          ∑ j ∈ range t, w j / (Nat.factorial (s-j+1) : ℝ) := by
      refine sum_congr rfl ?_
      intro j hj
      have hne : j ≠ p+1 := ne_of_lt (lt_of_lt_of_le (mem_range.mp hj) ht)
      simp only [v, if_neg hne]
    refine ⟨v, ?_⟩
    intro s hs
    rcases Nat.lt_or_eq_of_le hs with hlt | rfl
    · rw [previos s (s+1) hlt]
      exact hw s (Nat.le_of_lt_succ hlt)
    · rw [sum_range_succ, previos (p+1) (p+1) le_rfl]
      simp [v, S]

end ReinasExistencia
