import ReinasOperador.EnunciadosDominio
import ReinasOperador.Hojas

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

theorem domCelda : LeyDomCelda := by
  intro n hn i x hx
  let j := hojaFis i
  have hw : 0 < anchoHoja j := by unfold anchoHoja; split <;> norm_num
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : origenHoja j ≤ izFis i :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_pos hw hn').le)
  have hk : (↑(indiceFis i+1:ℕ):ℝ) ≤ n := by
    exact_mod_cast (Nat.succ_le_of_lt i.val.2.isLt)
  have hb : deFis i ≤ origenHoja j + anchoHoja j := by
    rw [← (particionHojas n hn j).2.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (div_pos hw hn').le)
  have h : x ∈ Icc (origenHoja j) (origenHoja j + anchoHoja j) :=
    ⟨ha.trans hx.1, hx.2.trans hb⟩
  change Dom j x
  generalize j = k at h ⊢
  have ht : (3 : Fin 6).val = 3 := rfl
  fin_cases k <;> norm_num [Dom, origenHoja, anchoHoja, Fin.ext_iff, ht] at h ⊢ <;> exact h

theorem normalizaCelda : LeyNormalizaCelda := by
  intro f a b z h L u hab ancho hz hL hlip hu
  have hp := sub_pos.mpr hab
  let t := (z-a)/(b-a)
  have ht : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hz.1) hp.le, (div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul]
    exact sub_le_sub hz.2 le_rfl
  let R := fun x => a + (b-a)*x
  have hR (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : R x ∈ Icc a b := by
    unfold R
    refine ⟨le_add_of_nonneg_right (mul_nonneg hp.le hx.1), ?_⟩
    linarith only [mul_le_of_le_one_right hp.le hx.2]
  refine ⟨fun x => f (R x), t, ht, ?_, hu.2 L hlip, ?_⟩
  · dsimp only [R, t]
    rw [mul_div_cancel₀ _ hp.ne', ← add_sub_assoc, add_sub_cancel_left]
  · intro x hx y hy
    calc
      _ ≤ L * |R y - R x| := hlip _ (hR x hx) _ (hR y hy)
      _ = (b-a)*L * |y-x| := by
        unfold R
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hp]
        ring
      _ ≤ 2*h*L * |y-x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ancho hL) (abs_nonneg _)

/-- La única condición de regularidad se usa dentro de cada hoja real. -/
theorem celdasDominio : LeyCeldasDominio := by
  intro n hn F q B L c hc tramos cota hL hm
  have geom := geometriaFisica n hn
  obtain ⟨m, u, v, hm', heq, hv, hu⟩ := mediasFisicas n hn cota hm
  refine ⟨tocadas (hojaFis (hn := hn)) izFis deFis c, m, u, v, ?_, heq, hv, ?_, ?_⟩
  · exact_mod_cast cincuenta geom hc hm'
  · intro i _
    exact ⟨cota _ _, (hu i).1 B (fun _ _ => cota _ _)⟩
  · intro i hi
    have libre : ∀ t ∈ c (hojaFis i), t ∉ Icc (izFis i) (deFis i) := by
      intro t ht hti
      apply hi
      exact Finset.mem_biUnion.mpr ⟨hojaFis i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hti⟩⟩⟩
    obtain ⟨hab, ancho⟩ := geom.ancho i
    exact normalizaCelda hab ancho (geom.nodo i) hL
      (tramos _ _ _ hab.le (fun _ hx => domCelda i hx) libre) (hu i)

end ReinasOperador
