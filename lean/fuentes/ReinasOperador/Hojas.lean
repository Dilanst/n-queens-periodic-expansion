import ReinasOperador.EnunciadosHojas
import ReinasOperador.Celdas
import Mathlib.Algebra.BigOperators.Fin

namespace ReinasOperador
open Set ReinasGanancia

/-- Las n celdas cerradas cubren cada hoja y sus interiores son disjuntos. -/
theorem particionHojas : LeyParticionHojas := by
  intro n hn j
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : 0 < anchoHoja j := by unfold anchoHoja; split <;> norm_num
  have h0 : bordeCelda n j 0 = origenHoja j := by simp [bordeCelda]
  have hfin : bordeCelda n j n = origenHoja j + anchoHoja j := by
    rw [bordeCelda, mul_div_cancel₀ _ hn'.ne']
  refine ⟨h0, hfin, ?_, ?_, ?_⟩
  · intro k
    unfold bordeCelda
    push_cast
    ring
  · intro i k hik
    have hi : (↑(i+1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (div_pos hw hn').le)
  · intro x hx
    have cubre (k : ℕ) (hk : k ≤ n) (hpos : 0 < k) (hder : x ≤ bordeCelda n j k) :
        ∃ i : Fin n, x ∈ Icc (bordeCelda n j i.val) (bordeCelda n j (i.val+1)) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hle : bordeCelda n j k ≤ x
        · exact ⟨⟨k,hk⟩, hle, hder⟩
        · have hk0 : k ≠ 0 := by
            intro he
            apply hle
            rw [he, h0]
            exact hx.1
          exact ih (by omega) (by omega) (le_of_not_ge hle)
    exact cubre n le_rfl hn (by rw [hfin]; exact hx.2)

theorem cardFisico : LeyCardFisico := by
  intro n hn
  have hne : huecoD n hn ≠ huecoA n hn := by
    unfold huecoD huecoA hojaD
    split <;> simp
  have hc : (ausentes n hn).card = 2 := by simp [ausentes, hne]
  refine ⟨hc, ?_⟩
  rw [Fintype.card_coe, presentes, Finset.card_compl, hc, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

theorem tamFisico : LeyTamFisico := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hn']
  exact_mod_cast ((cardFisico n hn).2.le.trans (Nat.sub_le _ _))

theorem geometriaFisica : LeyGeometriaFisica := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have anchura (i : Etiqueta n hn) : izFis i < deFis i ∧ deFis i - izFis i ≤ 2*(1/(n:ℝ)) := by
    have h := (particionHojas n hn (hojaFis i)).2.2.1 (indiceFis i)
    have hw : 0 < anchoHoja (hojaFis i) ∧ anchoHoja (hojaFis i) ≤ 2 := by
      unfold anchoHoja
      split <;> norm_num
    rw [← sub_pos, show deFis i - izFis i = anchoHoja (hojaFis i) / n from h,
      ← mul_div_assoc, mul_one]
    exact ⟨div_pos hw.1 hn', div_le_div_of_nonneg_right hw.2 hn'.le⟩
  refine ⟨anchura, ?_, ?_⟩
  · intro i
    have hi := (anchura i).1
    unfold nodoFis
    split
    · exact ⟨le_rfl, hi.le⟩
    · constructor <;> linarith only [hi]
  · intro i k hs hne
    have hdiff : indiceFis i ≠ indiceFis k := by
      intro heq
      apply hne
      exact Subtype.ext (Prod.ext hs (Fin.ext heq))
    unfold deFis izFis
    rw [hs]
    have ord := (particionHojas n hn (hojaFis k)).2.2.2.1
    rcases lt_or_gt_of_ne hdiff with h | h
    · exact Or.inl (ord _ _ h)
    · exact Or.inr (ord _ _ h)

/-- Las medias se separan en las celdas con muestra y las dos ausentes.
El peso h es el mismo también en las hojas oblicuas de densidad 1/2. -/
theorem mediasFisicas : LeyMediasFisicas := by
  intro n hn F q B cota datos
  obtain ⟨u, heq, hu⟩ := datos
  let v := fun j : Fin 2 => if j = 0 then u (huecoD n hn) else u (huecoA n hn)
  have hne : huecoD n hn ≠ huecoA n hn := by
    unfold huecoD huecoA hojaD
    split <;> simp
  have hv : (∑ j, v j) = ∑ i ∈ ausentes n hn, u i := by
    simp [v, Fin.sum_univ_two, ausentes, hne]
  have hsum : (∑ i : Etiqueta n hn, u i.val) = ∑ i ∈ presentes n hn, u i :=
    Finset.sum_coe_sort (presentes n hn) u
  refine ⟨2, fun i => u i.val, v, le_rfl, ?_, ?_, fun i => hu i.val⟩
  · rw [heq, hsum, hv, presentes, Finset.sum_compl_add_sum]
  · intro j
    have hb (i : Fin 6 × Fin n) : |u i| ≤ B := (hu i).1 B (fun _ _ => cota _ _)
    unfold v
    split <;> exact hb _

theorem celdasFisicas : LeyCeldasFisicas := by
  intro n hn F q B L c hc ht hB hL hm
  exact celdasInv (geometriaFisica n hn) hc ht hB hL (mediasFisicas n hn hB hm)

end ReinasOperador
