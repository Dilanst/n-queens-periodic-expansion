import ReinasTaylor.EnunciadosIntegral
import ReinasTaylor.Trazas

namespace ReinasTaylor
open Set

/-- En el segmento entre x e y la derivada del resto lineal está acotada
por M veces la longitud del segmento, en cualquiera de las orientaciones. -/
theorem errorLineal : LeyErrorLineal := by
  intro a b M f g hM hd hl x hx y hy
  have ha := le_min hx.1 hy.1
  have hb := max_le hx.2 hy.2
  have rect : Deriva (min x y) (max x y) (fun z => z-x) (fun _ => 1) :=
    fun z _ => recta _ _ z x
  have der := (hd.recorte ha hb).resta (rect.por producto (g x))
  have cota (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) :
      |g z - g x * 1| ≤ M * |y-x| := by
    rw [mul_one]
    apply (hl x hx z ⟨ha.trans hz.1, hz.2.trans hb⟩).trans
    apply mul_le_mul_of_nonneg_left _ hM
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact sub_le_sub hz.2 le_rfl
    · rw [min_eq_right hyx, max_eq_left hyx] at hz
      rw [abs_sub_comm z x, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hz.2),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact sub_le_sub_left hz.1 x
  calc
    _ = |f y - g x * (y-x) - (f x - g x * (x-x))| := by congr 1; ring
    _ ≤ M * |y-x| * |y-x| := lipDer der cota
      x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩
    _ = M * |y-x|^2 := by ring

/-- El mismo radio sirve para todas las secciones transversales,
incluido el caso M = 0. -/
theorem derivaCon (hr : LeyIntResta) (hp : LeyIntPor) (hc : LeyIntCota) :
    LeyDerivaIntegral := by
  intro a b M f g s r hM hf hg hd hl x hx ε hε
  have hK : 0 < M+1 := by positivity
  refine ⟨ε/(M+1), div_pos hε hK, ?_⟩
  intro y hy hxy
  have integ := hr (hr (hf y hy) (hf x hx)) (hp (hg x hx) (y-x))
  have resto : |s y - s x - (y-x)*r x| ≤ M * |y-x|^2 := by
    refine hc integ ?_
    intro t ht
    rw [mul_comm (y-x) (g x t)]
    exact errorLineal hM (hd t ht) (hl t ht) x hx y hy
  have escala : M * |y-x| ≤ ε := by
    calc
      _ ≤ (M+1) * |y-x| := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ = |y-x| * (M+1) := mul_comm _ _
      _ ≤ ε := (le_div_iff₀ hK).mp hxy
  rw [mul_comm (r x)]
  apply resto.trans
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right escala (abs_nonneg _)

end ReinasTaylor
