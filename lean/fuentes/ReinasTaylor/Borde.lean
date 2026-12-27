import ReinasTaylor.EnunciadosBorde
import ReinasTaylor.Taylor
import ReinasTaylor.Trazas

namespace ReinasTaylor
open ReinasExistencia Finset

/-- Para llegar al grado p-j basta la constante de Lipschitz de F p,
obtenida de la cota de F (p+1). Ambos puntos pertenecen a la misma pieza. -/
theorem bordeCon (h : LeyDosLados) : LeyBorde := by
  intro p n a b M F hf _hn j hj x hx y hy hxy
  have hl : Lip a b M (F p) :=
    lipDer (hf.1.d p le_rfl) (hf.2 (p+1) (Nat.succ_pos p) le_rfl)
  have resto : |F j y - poli F j (p-j) x y| ≤
      M * (|y-x|^(p-j+1) / (Nat.factorial (p-j+1) : ℝ)) := by
    cases p with
    | zero =>
      have hj0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa [poli] using hl x hx y hy
    | succ q =>
      have reg : Regular q a b M F :=
        ⟨hf.1.noNeg, fun k hk => hf.1.d k (Nat.le.step hk), hl⟩
      exact h reg j (q+1-j) (by omega) x hx y hy
  apply resto.trans
  rw [div_eq_mul_inv M]
  apply mul_le_mul_of_nonneg_left _ hf.1.noNeg
  have hfac : (1:ℝ) ≤ (Nat.factorial (p-j+1) : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (p-j+1))
  apply (div_le_self (by positivity) hfac).trans
  rw [← inv_pow, ← one_div]
  exact pow_le_pow_left₀ (abs_nonneg _) hxy _

/-- El factor n⁻ʲ lleva el error de cada campo al mismo orden p+1. -/
theorem evalCon (h : LeyBorde) : LeyEvalExt := by
  intro p n a b M F hf hn w x hx y hy hxy
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold evalExt aplica carga
  rw [← sum_sub_distrib, sum_mul, sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (pow_pos hn' j)]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h hf hn j hj' x hx y hy hxy) (abs_nonneg _))
    (pow_pos hn' j).le).trans
  rw [← mul_div_assoc, div_div, ← pow_add, show p-j+1+j = p+1 by omega]

end ReinasTaylor
