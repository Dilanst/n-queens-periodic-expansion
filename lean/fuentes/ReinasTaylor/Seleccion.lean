import ReinasTaylor.EnunciadosGanancia
namespace ReinasTaylor
open Set

/-- Las cotas inferiores de todas las pendientes admisibles a alguna
precisión forman un corte real. Su supremo sirve simultáneamente para
todos los puntos de la pieza, sin elegir una subsucesión de funciones. -/
theorem seleccion : LeySeleccion := by
  intro a b B f x h
  let ok (ε v : ℝ) := |v| ≤ B ∧ ∀ y ∈ Icc a b,
    |f y - f x - v*(y-x)| ≤ B*|y-x|^2 + ε
  let C : Set ℝ := {d | ∃ ε : ℝ, 0 < ε ∧ ∀ v, ok ε v → d ≤ v}
  have lo : -B ∈ C := ⟨1,one_pos,fun _ hv => (abs_le.mp hv.1).1⟩
  have ne : C.Nonempty := ⟨_,lo⟩
  have hi : ∀ d ∈ C, d ≤ B := by
    rintro d ⟨ε,hε,hd⟩
    obtain ⟨u,hu⟩ := h.2 ε hε
    exact (hd u hu).trans (abs_le.mp hu.1).2
  have hb : BddAbove C := ⟨B,fun _ hd => hi _ hd⟩
  let v := sSup C
  have hv : |v| ≤ B := abs_le.mpr ⟨le_csSup hb lo,csSup_le ne hi⟩
  have cerca (ε : ℝ) (hε : 0 < ε) : ∃ u, ok ε u ∧ |u-v| ≤ ε := by
    obtain ⟨d,hd,hdv⟩ := exists_lt_of_lt_csSup ne (show v-ε < v from sub_lt_self _ hε)
    obtain ⟨η,hη,hlo⟩ := hd
    have hsup : ∃ u, ok (min η ε) u ∧ u < v + ε := by
      by_contra hn
      have hc : v+ε ∈ C := ⟨min η ε,lt_min hη hε,fun u hu =>
        le_of_not_gt (fun hlt => hn ⟨u,hu,hlt⟩)⟩
      exact (not_lt_of_ge (show v+ε ≤ v from le_csSup hb hc)) (lt_add_of_pos_right v hε)
    obtain ⟨u,hu,huv⟩ := hsup
    have ampli {e : ℝ} (he : min η ε ≤ e) : ok e u :=
      ⟨hu.1,fun y hy => (hu.2 y hy).trans (add_le_add le_rfl he)⟩
    have hdu := hlo u (ampli (min_le_left η ε))
    refine ⟨u,ampli (min_le_right η ε),abs_le.mpr ⟨?_,?_⟩⟩ <;>
      linarith only [hdv,hdu,huv]
  refine ⟨v,hv,?_⟩
  intro y hy
  apply le_of_not_gt
  intro hn
  let dif := |f y - f x - v*(y-x)| - B*|y-x|^2
  have hd : 0 < dif := sub_pos.mpr hn
  have hc : 0 < 1+|y-x| := by positivity
  let ε := (dif/2)/(1+|y-x|)
  obtain ⟨u,hu,hcerca⟩ := cerca ε (div_pos (half_pos hd) hc)
  have hfinal : |f y - f x - v*(y-x)| ≤ B*|y-x|^2 + dif/2 := by
    calc
      _ = |(f y - f x - u*(y-x)) + (u-v)*(y-x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (B*|y-x|^2 + ε) + ε*|y-x| := by
        rw [abs_mul]
        exact add_le_add (hu.2 y hy) (mul_le_mul_of_nonneg_right hcerca (abs_nonneg _))
      _ = B*|y-x|^2 + ε*(1+|y-x|) := by ring
      _ = _ := by rw [show ε*(1+|y-x|) = dif/2 from div_mul_cancel₀ _ hc.ne']
  dsimp [dif] at hfinal
  linarith only [hn,hfinal]

end ReinasTaylor
