import ReinasNudos.Disco

/-! Unicidad de la matriz real obtenida por escalado, incluidos los ceros
del soporte. Los potenciales de fila y columna pueden no ser únicos. -/
namespace ReinasNudos.Unicidad
open ReinasFisica ReinasFisica.Coordenadas ReinasExtraccion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem escalada {I J : Type} [Fintype I] [Fintype J] {X Y : I → J → ℝ}
    (r : I → ℝ) (t : J → ℝ) (hy : ∀ i j, 0 ≤ Y i j)
    (h : ∀ i j, X i j = Y i j * Real.exp (r i + t j))
    (hf : ∀ i, ∑ j, X i j = ∑ j, Y i j)
    (hc : ∀ j, ∑ i, X i j = ∑ i, Y i j) : X = Y := by
  have hn (i : I) (j : J) : 0 ≤ (X i j - Y i j) * (r i + t j) := by
    rw [h]
    rcases le_total 0 (r i + t j) with hp | hp
    · exact mul_nonneg (sub_nonneg.mpr
        (le_mul_of_one_le_right (hy i j) (Real.one_le_exp_iff.mpr hp))) hp
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
        (mul_le_of_le_one_right (hy i j) (Real.exp_le_one_iff.mpr hp))) hp
  have h0 : (∑ i, ∑ j, (X i j - Y i j) * (r i + t j)) = 0 := by
    simp only [mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => (X i j - Y i j) * t j)]
    simp only [← sum_mul, sum_sub_distrib, hf, hc, sub_self, zero_mul, sum_const_zero, add_zero]
  funext i j
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun k _ => sum_nonneg (fun l _ => hn k l))).mp h0 i (mem_univ i)
  have hij := (sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp hi j (mem_univ j)
  rcases mul_eq_zero.mp hij with he | he
  · exact sub_eq_zero.mp he
  rw [h,he,Real.exp_zero,mul_one]

theorem menor {s : ℕ} {U : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {u v a b : Campo s}
    (h : ejesLibres U) (hm : ∀ i j, 0 ≤ M i j)
    (f : ∀ i, ∑ j, Vivos.matriz M u v h i j = 1)
    (g : ∀ j, ∑ i, Vivos.matriz M u v h i j = 1)
    (p : ∀ i, ∑ j, Vivos.matriz M a b h i j = 1)
    (q : ∀ j, ∑ i, Vivos.matriz M a b h i j = 1) :
    Vivos.matriz M u v h = Vivos.matriz M a b h := by
  refine escalada (fun i => Vivos.ejeA a U i - Vivos.ejeA u U i)
    (fun j => Vivos.ejeB b h j - Vivos.ejeB v h j) (Vivos.positiva hm h) ?_
    (fun i => (f i).trans (p i).symm) (fun j => (g j).trans (q j).symm)
  intro i j
  unfold Vivos.matriz
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  ring

end
end ReinasNudos.Unicidad
