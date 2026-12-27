import ReinasTaylor.EnunciadosGanancia
import ReinasTaylor.Variacion

namespace ReinasTaylor
open Set

/-- Cada extremo usa la mitad de la tolerancia uniforme.
La pendiente del aproximante en x sirve a la vez para todos los y. -/
theorem toca : LeyToca := by
  intro a b B f ha x hx
  refine ⟨ha.1, ?_⟩
  intro ε hε
  obtain ⟨F, G, hd, hg, he⟩ := ha.2 (ε/2) (by positivity)
  refine ⟨G x, hg.2.1 x hx, ?_⟩
  intro y hy
  have ey : |f y - F y| ≤ ε/2 := by rw [abs_sub_comm]; exact he y hy
  calc
    _ = |(F y - F x - G x*(y-x)) + ((f y - F y) + (F x - f x))| := by
      congr 1
      ring
    _ ≤ B*|y-x|^2 + (ε/2 + ε/2) :=
      (abs_add_le _ _).trans (add_le_add
        (errorLineal ha.1 hd hg.2.2 x hx y hy)
        ((abs_add_le _ _).trans (add_le_add ey (he x hx))))
    _ = B*|y-x|^2 + ε := by ring

/-- Los dos restos recíprocos cancelan los valores de f. Su suma
controla la diferencia entre las pendientes escogidas en x e y. -/
theorem paso : LeyPaso := by
  classical
  intro a b B f hB ht
  let g : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc a b then Classical.choose (ht x hx) else 0
  have tocaEn (x : ℝ) (hx : x ∈ Icc a b) : Toque a b B f x (g x) := by
    unfold g
    rw [dif_pos hx]
    exact Classical.choose_spec (ht x hx)
  refine ⟨g, ?_, by positivity, ?_, ?_⟩
  · intro x hx ε hε
    have hK : 0 < B+1 := by positivity
    refine ⟨ε/(B+1), div_pos hε hK, ?_⟩
    intro y hy hr
    have escala : B * |y-x| ≤ ε := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _)).trans ((le_div_iff₀ hK).mp hr)
    apply ((tocaEn x hx).2 y hy).trans
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right escala (abs_nonneg _)
  · intro x hx
    exact (tocaEn x hx).1.trans (by linarith only [hB])
  · intro x hx y hy
    by_cases he : y = x
    · subst y
      simp
    have hyx := (tocaEn y hy).2 x hx
    rw [abs_sub_comm x y] at hyx
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr he))
    rw [← abs_mul]
    calc
      _ = |(f y - f x - g x*(y-x)) + (f x - f y - g y*(x-y))| := by
        congr 1
        ring
      _ ≤ B*|y-x|^2 + B*|y-x|^2 :=
        (abs_add_le _ _).trans (add_le_add ((tocaEn x hx).2 y hy) hyx)
      _ = 2 * B * |y-x| * |y-x| := by ring

end ReinasTaylor
