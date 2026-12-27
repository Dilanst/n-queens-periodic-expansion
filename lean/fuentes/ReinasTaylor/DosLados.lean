import ReinasTaylor.EnunciadosBorde
import ReinasTaylor.Taylor

namespace ReinasTaylor
open Set

/-- Al avanzar hacia la izquierda la barrera se anula en el extremo
derecho. Se usa su opuesta, cuya derivada domina ambos signos del error. -/
theorem dosLados : LeyDosLados := by
  intro p a b M F reg
  have cambio (s : ℕ) (x z : ℝ) : (-1:ℝ)^s * mon s x z = mon s z x := by
    unfold mon
    rw [← mul_div_assoc, ← mul_pow, neg_one_mul, neg_sub]
  have barrera (x y : ℝ) (s : ℕ) :
      Deriva y x (fun z => -(M * mon (s+1) z x)) (fun z => M * mon s z x) := by
    have h := (monDeriva y x s x).por producto (M * (-1:ℝ)^s)
    have h₁ (z : ℝ) : M * (-1:ℝ)^s * mon (s+1) x z = -(M * mon (s+1) z x) := by
      rw [← cambio (s+1) x z, pow_succ (-1:ℝ) s]
      ring
    have h₂ (z : ℝ) : M * (-1:ℝ)^s * mon s x z = M * mon s z x := by
      rw [mul_assoc, cambio]
    simpa only [h₁, h₂] using h
  have compararIzq {x y : ℝ} (s : ℕ) {f g : ℝ → ℝ} (hyx : y ≤ x)
      (hf : Deriva y x f g) (hg : ∀ z ∈ Icc y x, |g z| ≤ M * mon s z x)
      (hfx : f x = 0) : |f y| ≤ M * mon (s+1) y x := by
    have hu := barrera x y s
    have sup := comparar hyx (hu.suma hf) (fun z hz => by
      linarith only [(abs_le.mp (hg z hz)).1])
    have inf := comparar hyx (hu.resta hf) (fun z hz => sub_nonneg.mpr (abs_le.mp (hg z hz)).2)
    have hx : -(M * mon (s+1) x x) = 0 := by simp [mon]
    rw [hx, hfx] at sup inf
    exact abs_le.mpr ⟨by linarith only [inf], by linarith only [sup]⟩
  have izq : ∀ (j r : ℕ), j+r=p+1 → ∀ x y : ℝ, a ≤ y → y ≤ x → x ≤ b →
      |F j y - poli F j r x y| ≤ M * mon (r+1) y x := by
    intro j r
    induction r generalizing j with
    | zero =>
      intro hj x y hay hyx hxb
      have hl := reg.l x ⟨hay.trans hyx, hxb⟩ y ⟨hay, hyx.trans hxb⟩
      rw [show j=p+1 by omega]
      rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)] at hl
      simpa [poli, mon] using hl
    | succ r ih =>
      intro hj x y hay hyx hxb
      have hf := (reg.d j (by omega)).recorte hay hxb
      have hg := poliDeriva y x F j r x
      refine compararIzq (r+1) hyx (hf.resta hg) ?_ ?_
      · intro z hz
        exact ih (j+1) (by omega) x z (hay.trans hz.1) hz.2 hxb
      · simp only [poliInicio, sub_self]
  intro j r hj x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact taylor reg j r hj x y hx.1 hxy hy.2
  · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact izq j r hj x y hy.1 hyx hx.2

end ReinasTaylor
