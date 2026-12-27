import ReinasTaylor.EnunciadosGanancia
import ReinasTaylor.Trazas

namespace ReinasTaylor
open Set

/-- Primero se conserva el intervalo de y y se cambia el integrando.
Después se desplazan ambos extremos con la primitiva de x. En el primer
paso w se evalúa en el mismo punto transversal en los dos productos. -/
theorem fijo : LeyFijo := by
  intro a b l r B U V S W u v w g G hB hU hV hS hW hu hv hI hw hg hl hd
  have hG (x : ℝ) (hx : x ∈ Icc a b) : Lip l r (B*U) (G x) := by
    apply lipDer (hd x hx)
    intro t ht
    rw [abs_mul]
    exact mul_le_mul (hw t ht) (hg x hx t ht) (abs_nonneg _) hB
  have hBU := mul_nonneg hB hU
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx
    obtain ⟨hux, hvx, hlen⟩ := hI x hx
    calc
      |G x (v x) - G x (u x)| ≤ B*U * |v x - u x| := hG x hx _ hux _ hvx
      _ ≤ B*U*W := mul_le_mul_of_nonneg_left hlen hBU
      _ ≤ B*U*W + B*V*W + 2*B*U*S :=
        (le_add_of_nonneg_right (by positivity : 0 ≤ B*V*W)).trans
          (le_add_of_nonneg_right (by positivity))
  · intro x hx y hy
    obtain ⟨hux, hvx, _⟩ := hI x hx
    obtain ⟨huy, hvy, hlen⟩ := hI y hy
    have hdiff : Lip l r (B * (V * |y-x|)) (fun t => G y t - G x t) := by
      apply lipDer ((hd y hy).resta (hd x hx))
      intro t ht
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hw t ht) (hl t ht x hx y hy) (abs_nonneg _) hB
    have hcentro : |G y (v y) - G x (v y) - (G y (u y) - G x (u y))| ≤
        B * (V * |y-x|) * W :=
      (hdiff _ huy _ hvy).trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hsup : |G x (v y) - G x (v x)| ≤ B*U * (S * |y-x|) :=
      (hG x hx _ hvx _ hvy).trans (mul_le_mul_of_nonneg_left (hv x hx y hy) hBU)
    have hinf : |G x (u x) - G x (u y)| ≤ B*U * (S * |y-x|) := by
      rw [abs_sub_comm]
      exact (hG x hx _ hux _ huy).trans (mul_le_mul_of_nonneg_left (hu x hx y hy) hBU)
    calc
      _ = |(G y (v y) - G x (v y) - (G y (u y) - G x (u y))) +
          (G x (v y) - G x (v x)) + (G x (u x) - G x (u y))| := by congr 1; ring
      _ ≤ B * (V * |y-x|) * W + B*U * (S * |y-x|) + B*U * (S * |y-x|) :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hcentro hsup)) hinf)
      _ = (B*V*W + 2*B*U*S) * |y-x| := by ring
      _ ≤ (B*U*W + B*V*W + 2*B*U*S) * |y-x| :=
        mul_le_mul_of_nonneg_right
          (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl) (abs_nonneg _)

end ReinasTaylor
