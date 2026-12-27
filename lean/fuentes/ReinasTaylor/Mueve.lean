import ReinasTaylor.EnunciadosCentro
import ReinasTaylor.Trazas

namespace ReinasTaylor
open ReinasExistencia Set Finset

/-- Solo se deriva respecto al centro t de la expansión en [x,z].
El punto virtual y interviene en el monomio y puede sobrepasar b. -/
theorem mueveCon (h : LeyCentro) : LeyMueve := by
  intro p n a b M F hf hn w x z y hx hxz hz paso hzy hxy
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have campo (j : ℕ) (hj : j ≤ p) :
      |poli F j (p-j) z y - poli F j (p-j) x y| ≤ M / (n:ℝ)^(p-j+1) := by
    have ind : j + (p-j) ≤ p := by omega
    have hd := (h hf.1 ind y).recorte hx hz
    have cota (t : ℝ) (ht : t ∈ Icc x z) :
        |F (j+(p-j)+1) t * mon (p-j) t y| ≤ M / (n:ℝ)^(p-j) := by
      have h0 : 0 ≤ y-t := sub_nonneg.mpr (ht.2.trans hzy)
      have h1 : y-t ≤ 1/(n:ℝ) := (sub_le_sub_left ht.1 y).trans hxy
      have hF := hf.2 (p+1) (Nat.succ_pos p) le_rfl t ⟨hx.trans ht.1, ht.2.trans hz⟩
      rw [show j+(p-j) = p by omega, abs_mul, div_eq_mul_inv]
      apply mul_le_mul hF _ (abs_nonneg _) hf.1.noNeg
      have hfac : (1:ℝ) ≤ (Nat.factorial (p-j) : ℝ) := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (p-j))
      unfold mon
      rw [abs_of_nonneg (div_nonneg (pow_nonneg h0 _) (zero_le_one.trans hfac))]
      apply (div_le_self (pow_nonneg h0 _) hfac).trans
      rw [← inv_pow, ← one_div]
      exact pow_le_pow_left₀ h0 h1 _
    apply (lipDer hd cota x ⟨le_rfl,hxz⟩ z ⟨hxz,le_rfl⟩).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hxz)]
    apply (mul_le_mul_of_nonneg_left paso
      (div_nonneg hf.1.noNeg (pow_pos hn' (p-j)).le)).trans
    rw [one_div, ← div_eq_mul_inv, div_div, ← pow_succ]
  unfold evalExt aplica carga
  rw [← sum_sub_distrib, sum_mul, sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (pow_pos hn' j)]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (campo j hj') (abs_nonneg _)) (pow_pos hn' j).le).trans
  rw [← mul_div_assoc, div_div, ← pow_add, show p-j+1+j = p+1 by omega]

end ReinasTaylor
