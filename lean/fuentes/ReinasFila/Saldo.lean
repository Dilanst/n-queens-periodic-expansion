import ReinasFila.SaldoMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
variable {n t : ℕ}

theorem saldoVista : LeySaldoVista := by
  intro n φ π a
  have hs : univ.filter (fun i : Fin n => ∃ j, (vista π a).2 j = some i) =
      filasRuta π a.1 := by
    ext i
    simp only [filasRuta,mem_filter,mem_univ,true_and,vista]
    constructor
    · rintro ⟨j,h⟩
      split at h
      next hj =>
        have e : π j = i := Option.some.inj h
        rwa [← e,π.symm_apply_apply]
      next => contradiction
    · intro hi
      exact ⟨π.symm i,by rw [if_pos hi,π.apply_symm_apply]⟩
  rw [saldo,hs]

theorem saltoSaldo : LeySaltoSaldo := by
  intro n t φ π hn z z'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hs : filasRuta π (t+1) = insert (π ⟨t,hn⟩) (filasRuta π t) := by
    ext i
    rw [filaSiguiente π hn,mem_insert]
  have hu : π ⟨t,hn⟩ ∉ filasRuta π t := fun hi => filaDistinta hn hi rfl
  rw [saldoVista,saldoVista]
  change (n:ℝ) * ((∑ i ∈ filasRuta π (t+1), φ i)/n - (∑ i ∈ filasRuta π t, φ i)/n) = _
  rw [hs,sum_insert hu,←sub_div,add_sub_cancel_right]
  field_simp

theorem restoSaldo : LeyRestoSaldo := by
  intro n t φ π hn z hφ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hs := (sum_add_sum_compl (filasRuta π t) φ).trans hφ
  rw [saldoVista]
  change _ = -(n : ℝ) * ((∑ i ∈ filasRuta π t, φ i) / n)
  calc
    _ = -(∑ i ∈ filasRuta π t, φ i) := by linarith
    _ = _ := by field_simp; exact mul_comm _ _

end
end ReinasFila
