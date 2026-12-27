import ReinasTaylor.EnunciadosReciproca

namespace ReinasTaylor
open Set

/-- La diferencia de recíprocos lleva un factor inverso de cada extremo. -/
theorem inv0Cota : LeyInv0 := by
  intro a b B U f hf sep
  have hB := hf.1
  have hU := sep.1
  have hBU : 0 ≤ B*U^2 := mul_nonneg hB (sq_nonneg U)
  have hinv (x : ℝ) (hx : x ∈ Icc a b) : |(f x)⁻¹| ≤ U := by
    rw [abs_of_pos (inv_pos.mpr (sep.2 x hx).1)]
    exact (sep.2 x hx).2
  refine ⟨add_nonneg hU hBU, fun x hx => (hinv x hx).trans (le_add_of_nonneg_right hBU), ?_⟩
  intro x hx y hy
  calc
    |(f y)⁻¹ - (f x)⁻¹| = |(f y)⁻¹| * |f y - f x| * |(f x)⁻¹| := by
      rw [inv_sub_inv' (sep.2 y hy).1.ne' (sep.2 x hx).1.ne', abs_mul, abs_mul,
        abs_sub_comm (f x)]
    _ ≤ U * (B * |y-x|) * U :=
      mul_le_mul (mul_le_mul (hinv y hy) (hf.2.2 x hx y hy) (abs_nonneg _) hU)
        (hinv x hx) (abs_nonneg _) (by positivity)
    _ = B * U^2 * |y-x| := by ring
    _ ≤ inv0 B U * |y-x| := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hU) (abs_nonneg _)

/-- El resto es suma del resto de f multiplicado por el cuadrado del
inverso y un término con dos incrementos. La cota Lipschitz del inverso
permite absorber este último al reducir el radio. -/
theorem derivaInv : LeyDerivaInv := by
  intro a b B U f g hf sep hd x hx ε hε
  let V := inv0 B U
  have hv := inv0Cota hf sep
  have hV : 0 ≤ V := hv.1
  have hB := hf.1
  have hi : |(f x)⁻¹| ≤ V := hv.2.1 x hx
  let H := V * V + B * V * V
  have hH : 0 < H + 1 := by unfold H; positivity
  let η := ε / (H+1)
  have hη : 0 < η := div_pos hε hH
  have hηH : η * H ≤ ε := by
    calc
      _ ≤ η * (H+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε := div_mul_cancel₀ _ hH.ne'
  obtain ⟨r, hr, hder⟩ := hd x hx η hη
  refine ⟨min r η, lt_min hr hη, ?_⟩
  intro y hy hδ
  obtain ⟨hy₁, hy₂⟩ := le_min_iff.mp hδ
  have hdiff : |(f y)⁻¹ - (f x)⁻¹| ≤ V * η :=
    (hv.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_left hy₂ hV)
  have iden : (f y)⁻¹ - (f x)⁻¹ - (-g x) * ((f x)⁻¹ * (f x)⁻¹) * (y-x) =
      -((f y - f x - g x * (y-x)) * (f x)⁻¹ * (f x)⁻¹ +
        (f y - f x) * ((f y)⁻¹ - (f x)⁻¹) * (f x)⁻¹) := by
    conv_lhs => rw [inv_sub_inv' (sep.2 y hy).1.ne' (sep.2 x hx).1.ne']
    ring
  rw [iden, abs_neg]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ η * |y-x| * V * V + B * |y-x| * (V * η) * V := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (mul_le_mul (hder y hy hy₁) hi (abs_nonneg _) (by positivity))
          hi (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul (hf.2.2 x hx y hy) hdiff (abs_nonneg _) (by positivity))
          hi (abs_nonneg _) (by positivity))
    _ = η * H * |y-x| := by unfold H; ring
    _ ≤ ε * |y-x| := mul_le_mul_of_nonneg_right hηH (abs_nonneg _)

end ReinasTaylor
