import ReinasGanancia.EnunciadosCompuerta
import ReinasGanancia.Area
import ReinasGanancia.Tira
import ReinasTaylor.Aplicacion

namespace ReinasGanancia
open ReinasTaylor Set

/-- La ecuación de margen proporciona una primitiva en la coordenada
normalizada. Se recupera una primitiva en el intervalo físico y se usa
la cota del campo para controlar la inversa del denominador. -/
theorem compuerta : LeyCompuerta := by
  classical
  have fisica {c d I : ℝ} {w : ℝ → ℝ} (hcd : c ≤ d) (hi : Area c d w I) :
      ∃ H, Deriva c d H w := by
    rcases eq_or_lt_of_le hcd with he | hlt
    · -- En un intervalo puntual la derivada relativa admite cualquier valor.
      subst d
      refine ⟨fun _ => 0, ?_⟩
      intro x hx ε _
      refine ⟨1, one_pos, ?_⟩
      intro y hy _
      have hyx : y = x := le_antisymm (hy.2.trans hx.1) (hx.2.trans hy.1)
      simp [hyx]
    · obtain ⟨Q, hQ, _⟩ := hi
      have hp : 0 < d-c := sub_pos.mpr hlt
      let s := (d-c)⁻¹
      let t := -(s*c)
      have cambio (z : ℝ) : s*z+t = (z-c)/(d-c) := by
        unfold t s
        ring
      have mapa (z : ℝ) (hz : z ∈ Icc c d) : s*z+t ∈ Icc (0:ℝ) 1 := by
        rw [cambio]
        exact ⟨div_nonneg (sub_nonneg.mpr hz.1) hp.le,
          (div_le_one hp).mpr (sub_le_sub hz.2 le_rfl)⟩
      refine ⟨fun z => Q (s*z+t), ?_⟩
      intro z hz
      have h := afin mapa (hQ _ (mapa z hz))
      have punto : c+(d-c)*(s*z+t) = z := by
        rw [cambio, mul_div_cancel₀ _ hp.ne']
        ring
      have factor : s*(d-c) = 1 := inv_mul_cancel₀ hp.ne'
      dsimp only at h
      rw [punto, ← mul_assoc, factor, one_mul] at h
      exact h
  intro a b L R σ p u v u' v' f F ha _hab hb orden hu hv cota ec regular
  obtain ⟨B, hB⟩ := cota
  have sub (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Icc (L:ℝ) R :=
    ⟨ha.trans hx.1, hx.2.trans hb⟩
  have datos (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ I, Area (u x) (v x) (F x) I ∧ 0 < I+σ ∧ f x = (I+σ)⁻¹ := by
    rw [hu x hx, hv x hx]
    exact ec x (sub x hx)
  have ex (x : ℝ) (hx : x ∈ Icc a b) : ∃ H, Deriva (u x) (v x) H (F x) := by
    obtain ⟨_, hi, _⟩ := datos x hx
    exact fisica (orden x hx) hi
  let G : Peso := fun x => if hx : x ∈ Icc a b then Classical.choose (ex x hx) else 0
  have hG : Tramo a b u v F G := by
    intro x hx
    unfold G
    rw [dif_pos hx]
    exact Classical.choose_spec (ex x hx)
  have identidad (x : ℝ) (hx : x ∈ Icc a b) :
      0 < valor G u v x + σ ∧ f x = (valor G u v x + σ)⁻¹ := by
    obtain ⟨I, hi, hpos, he⟩ := datos x hx
    have hvx : I = valor G u v x := unicaArea hi
      (primitivaArea (hG x hx) ⟨le_rfl, orden x hx⟩ ⟨orden x hx, le_rfl⟩)
    rw [← hvx]
    exact ⟨hpos, he⟩
  have sep : Separado a b B (fun x => valor G u v x + σ) := by
    refine ⟨hB.1, ?_⟩
    intro x hx
    obtain ⟨hpos, he⟩ := identidad x hx
    refine ⟨hpos, ?_⟩
    rw [← he]
    exact (le_abs_self _).trans (hB.2.1 x (sub x hx))
  obtain ⟨C, hC⟩ := regSuma (regular G hG) (regK a b (p+1) σ)
  have hr : Reg a b (p+1) (fun x => (valor G u v x + σ)⁻¹) :=
    ⟨_, inverso hC sep⟩
  exact regIgual hr (fun x hx => (identidad x hx).2)

end ReinasGanancia
