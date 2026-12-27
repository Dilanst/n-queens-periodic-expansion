import ReinasTaylor.EnunciadosComparar

namespace ReinasTaylor
open Set

/-- Si los extremos violan la comparación, una recta de pendiente negativa
que pasa por el extremo izquierdo queda por encima de f en el derecho.
En el supremo de los puntos donde f alcanza la recta, una misma estimación
de la pendiente sirve a la izquierda y a la derecha dentro del intervalo. -/
theorem comparar : LeyComparar := by
  intro a b f g hab hf hg
  by_contra h
  have hba : f b < f a := lt_of_not_ge h
  have hlen : 0 < b - a + 1 := by linarith only [hab]
  let ε := (f a - f b) / (b - a + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hba) hlen
  have hgap : ε * (b - a + 1) = f a - f b := div_mul_cancel₀ _ hlen.ne'
  let S : Set ℝ := {t | t ∈ Icc a b ∧ f a - ε * (t - a) ≤ f t}
  have ha : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
  have hne : S.Nonempty := ⟨a, ha⟩
  have hbound : ∀ t ∈ S, t ≤ b := fun _ ht => ht.1.2
  have hb : BddAbove S := ⟨b, fun _ ht => hbound _ ht⟩
  let c := sSup S
  have hc : c ∈ Icc a b := ⟨le_csSup hb ha, csSup_le hne hbound⟩
  obtain ⟨δ, hδ, hpend⟩ := hf c hc ε he
  have hgc := hg c hc
  have hleft : f a - ε * (c - a) ≤ f c := by
    obtain ⟨x, hx, hxlo⟩ := exists_lt_of_lt_csSup hne
      (show c - δ < c from sub_lt_self _ hδ)
    have hxhi : x ≤ c := le_csSup hb hx
    have hxabs : |x - c| ≤ δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxhi)]
      linarith only [hxlo]
    have hxest := (abs_le.mp (hpend x hx.1 hxabs)).2
    rw [abs_of_nonpos (sub_nonpos.mpr hxhi)] at hxest
    have hxg := mul_nonpos_of_nonneg_of_nonpos hgc (sub_nonpos.mpr hxhi)
    linarith only [hx.2, hxest, hxg]
  have hcb : c < b := by
    refine lt_of_le_of_ne hc.2 ?_
    intro hce
    rw [hce] at hleft
    linarith only [he, hgap, hleft]
  let y := min b (c + δ)
  have hcy : c < y := lt_min hcb (lt_add_of_pos_right _ hδ)
  have hy : y ∈ Icc a b := ⟨hc.1.trans hcy.le, min_le_left _ _⟩
  have hyabs : |y - c| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hcy.le)]
    linarith only [show y ≤ c + δ from min_le_right _ _]
  have hyest := (abs_le.mp (hpend y hy hyabs)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hcy.le)] at hyest
  have hyg := mul_nonneg hgc (sub_nonneg.mpr hcy.le)
  have hyS : y ∈ S := ⟨hy, by linarith only [hleft, hyest, hyg]⟩
  exact (not_lt_of_ge (le_csSup hb hyS)) hcy

end ReinasTaylor
