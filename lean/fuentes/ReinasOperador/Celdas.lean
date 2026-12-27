import ReinasOperador.EnunciadosCeldas
import ReinasGanancia.InversaCeldas

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

/-- Dos celdas distintas que contienen t sólo pueden compartir un extremo.
En una t es el extremo derecho y en la otra hay longitud a su derecha. -/
theorem dosCeldas : LeyDosCeldas := by
  intro ι _ s l r z h geom j t
  let lado := fun i : ι => decide (t < r i)
  have hinj : (inciden s l r j t : Set ι).InjOn lado := by
    intro i hi k hk he
    obtain ⟨hsi, hti⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hsk, htk⟩ := (Finset.mem_filter.mp hk).2
    by_contra hne
    rcases geom.separa i k (hsi.trans hsk.symm) hne with h1 | h2
    · have hi' : ¬t < r i := not_lt.mpr (h1.trans htk.1)
      have hk' : t < r k := lt_of_le_of_lt (hti.2.trans h1) (geom.ancho k).1
      simp [lado, hi', hk'] at he
    · have hk' : ¬t < r k := not_lt.mpr (h2.trans hti.1)
      have hi' : t < r i := lt_of_le_of_lt (htk.2.trans h2) (geom.ancho i).1
      simp [lado, hi', hk'] at he
  have hcard := Finset.card_le_card_of_injOn lado (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

theorem cincuenta : LeyCincuenta := by
  intro ι _ _ s l r z h c m geom hc hm
  have hoja (j : Fin 6) : ((c j).biUnion (inciden s l r j)).card ≤ 8 := by
    have h2 := Finset.card_biUnion_le_card_mul (c j) (inciden s l r j) 2
      (fun t _ => dosCeldas geom j t)
    exact h2.trans (Nat.mul_le_mul_right 2 (hc j))
  have h6 := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 6))
    (fun j => (c j).biUnion (inciden s l r j)) 8 (fun j _ => hoja j)
  have h48 : (tocadas s l r c).card ≤ 48 := by simpa [tocadas] using h6
  omega

/-- El ancho físico aparece al pasar a [0,1]. En las celdas con cortes
la comparación se reduce a dos cotas de módulo. -/
theorem celdasInv : LeyCeldasInv := by
  intro ι _ _ s l r z F c q h L B geom hc tramos cota hL medias
  obtain ⟨m, u, v, hm, heq, hv, hu⟩ := medias
  refine ⟨tocadas s l r c, m, u, v, ?_, heq, hv, ?_, ?_⟩
  · exact_mod_cast cincuenta geom hc hm
  · intro i _
    exact ⟨cota _ _, (hu i).1 B (fun _ _ => cota _ _)⟩
  · intro i hi
    have sinCorte : ∀ x ∈ c (s i), x ∉ Icc (l i) (r i) := by
      intro x hx hxi
      apply hi
      exact Finset.mem_biUnion.mpr ⟨s i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxi⟩⟩⟩
    obtain ⟨hlt, hancho⟩ := geom.ancho i
    have hpos := sub_pos.mpr hlt
    have hlip := tramos (s i) (l i) (r i) hlt.le sinCorte
    have hnodo := geom.nodo i
    let t := (z i - l i) / (r i - l i)
    have ht : t ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hnodo.1) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
      rw [one_mul]
      exact sub_le_sub hnodo.2 le_rfl
    let coord := fun x => l i + (r i - l i)*x
    have dentro (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : coord x ∈ Icc (l i) (r i) := by
      unfold coord
      refine ⟨le_add_of_nonneg_right (mul_nonneg hpos.le hx.1), ?_⟩
      linarith only [mul_le_of_le_one_right hpos.le hx.2]
    refine ⟨fun x => F (s i) (coord x), t, ht, ?_, (hu i).2 L hlip, ?_⟩
    · dsimp only [coord, t]
      rw [mul_div_cancel₀ _ hpos.ne', ← add_sub_assoc, add_sub_cancel_left]
    · intro x hx y hy
      calc
        _ ≤ L * |coord y - coord x| := hlip _ (dentro x hx) _ (dentro y hy)
        _ = (r i - l i)*L * |y-x| := by
          unfold coord
          rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hpos]
          ring
        _ ≤ 2*h*L * |y-x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hancho hL) (abs_nonneg _)

theorem cuadraturaSeis : LeyCuadraturaSeis := by
  intro ι _ _ s l r z F c q h L B hh ht geom hc tramos cota hL medias
  have hB := (abs_nonneg _).trans (cota 0 0)
  have hcel := celdasInv geom hc tramos cota hL medias
  have hq := cuadraturaInv hh ht hL hB hcel
  norm_num at hq
  exact hq

end ReinasOperador
