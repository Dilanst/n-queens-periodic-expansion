import ReinasFila.ColumnaMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem leidasVista : LeyLeidasVista := by
  intro n π a
  ext i
  simp only [leidas, filasRuta, mem_filter, mem_univ, true_and, vista]
  constructor
  · rintro ⟨j,h⟩
    split at h
    next hj =>
      have e : π j = i := Option.some.inj h
      rwa [← e,π.symm_apply_apply]
    next => contradiction
  · intro hi
    exact ⟨π.symm i,by rw [if_pos hi,π.apply_symm_apply]⟩

theorem leidasInserta : LeyLeidasInserta := by
  intro n t π hn z r k
  have hs : leidas (vista π (t,z)) = filasRuta π t := leidasVista π (t,z)
  rw [← hs]
  ext i
  simp only [mem_insert, leidas, mem_filter, mem_univ, true_and, inserta, vista]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j.val < t
    · exact Or.inr ⟨j, by rw [if_pos h] at hj ⊢; exact hj⟩
    · rw [if_neg h] at hj
      split at hj
      · exact Or.inl (Option.some.inj hj).symm
      · contradiction
  · rintro (rfl | ⟨j,hj⟩)
    · exact ⟨⟨t,hn⟩, by simp⟩
    · by_cases h : j.val < t
      · exact ⟨j, by rw [if_pos h] at hj ⊢; exact hj⟩
      · rw [if_neg h] at hj
        contradiction

theorem saldoColVista : LeySaldoColVista := by
  intro n φ π a
  rw [saldoCol, leidasVista] <;> rfl

theorem restoSaldoCol : LeyRestoSaldoCol := by
  intro n t φ π hn z hφ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hs := (sum_add_sum_compl ((filasRuta π t).image z) φ).trans hφ
  rw [saldoColVista]
  change _ = -(n : ℝ) * ((∑ i ∈ (filasRuta π t).image z, φ i) / n)
  calc
    _ = -(∑ i ∈ (filasRuta π t).image z, φ i) := by linarith
    _ = _ := by field_simp; exact mul_comm _ _

theorem cambioSaldoCol : LeyCambioSaldoCol := by
  intro n t φ π hn z r k hr hk
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have fresh := mem_compl.mp hr
  have free : k ∉ (filasRuta π t).image z := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact ((mem_filter.mp hk).2 i hi).1 eq.symm
  have old : (filasRuta π t).image (Function.update z r k) = (filasRuta π t).image z := by
    apply image_congr
    intro i hi
    have h : i ≠ r := fun eq => fresh (eq ▸ (show i ∈ filasRuta π t from hi))
    exact Function.update_of_ne h _ _
  rw [cambio, saldoColVista, saldoCol, leidasInserta π hn z r k]
  change (n : ℝ) * ((∑ i ∈ (insert r (filasRuta π t) : Finset _).image (Function.update z r k),
    φ i) / n - (∑ i ∈ (filasRuta π t).image z, φ i) / n) = _
  rw [image_insert, Function.update_self, old, sum_insert free, ← sub_div, add_sub_cancel_right]
  field_simp

theorem cambioSaldo : LeyCambioSaldo := by
  intro n t φ π hn z r k hr
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  rw [cambio, saldoVista]
  change (n : ℝ) * ((∑ i ∈ leidas (inserta π t z r k), φ i) / n -
    (∑ i ∈ filasRuta π t, φ i) / n) = _
  rw [leidasInserta π hn z r k, sum_insert (mem_compl.mp hr), ← sub_div, add_sub_cancel_right]
  field_simp

end
end ReinasFila

#print axioms ReinasFila.leidasVista
#print axioms ReinasFila.leidasInserta
#print axioms ReinasFila.saldoColVista
#print axioms ReinasFila.restoSaldoCol
#print axioms ReinasFila.cambioSaldoCol
#print axioms ReinasFila.cambioSaldo
