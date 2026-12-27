import ReinasMomentos.MallaDos
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

theorem mediaRestaS {f g k : ℝ → ℝ} {c C : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∀ i : Fin n, |f (medio i) - (g (medio i) + k (medio i)/c)| ≤ C) :
    |centroS f n - (centroS g n + centroS k n/c)| ≤ C := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hsum : |∑ i : Fin n, (f (medio i) - (g (medio i) + k (medio i)/c))| ≤
      ∑ _i : Fin n, C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib,
    sum_add_distrib, ← sum_div, mul_comm] at hsum
  have h' := (div_le_iff₀ hp).mpr hsum
  rw [← abs_of_pos hp, ← abs_div] at h'
  unfold centroS
  rw [sub_div,add_div,div_right_comm _ c] at h'
  exact h'

theorem precioCuadradoS {f : ℝ → ℝ → ℝ} {I J : Campos} {M A B : ℝ}
    (h : BandasS f I J M A B) (n : ℕ) (hn : 0 < n) :
    |cuadradoS f n - (areaS I + (bordeS I + areaS J)/(n:ℝ)^2)| ≤
      (8*M+5*A+5*B)/(n:ℝ)^4 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hr : |cuadradoS f n - (centroS (I 1) n + centroS (J 1) n/(n:ℝ)^2)| ≤
      8*M/(n:ℝ)^4 := by
    apply mediaRestaS hn
    intro i
    obtain ⟨L,R,hi,hI,hJ⟩ := h.filas _ (limitesS i)
    rw [hI,hJ]
    exact filaS i hi
  have hI := (centroTresS h.intFila).1 n hn
  have hJ := div_le_div_of_nonneg_right (centroUnoS h.intBorde hn) (sq_nonneg (n:ℝ))
  have eq : ∀ x : ℝ, |x| / (n:ℝ)^2 = |x/(n:ℝ)^2| := fun x => by
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
  rw [eq,div_div (5*B),← pow_add] at hJ
  rw [abs_le] at hr hI hJ ⊢
  constructor
  · linear_combination hr.1 + hI.1 + hJ.1
  · linear_combination hr.2 + hI.2 + hJ.2

theorem corteCuadradoS : LeyCuadradoS := by
  intro f I J M A B h
  have hc : 0 ≤ 8*M+5*A+5*B := by
    linarith only [h.noNeg,h.intFila.1.noNeg,h.intBorde.1.noNeg]
  have hq := aCorteS hc (precioCuadradoS h)
  exact ⟨precioCuadradoS h,hq,fun _ => ramaConstante (c:=areaS I) hq (fun _ => rfl)⟩

end
end ReinasMomentos

