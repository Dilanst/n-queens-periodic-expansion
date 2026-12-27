import ReinasTramo.Rango

namespace ReinasTramo
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

/-- En un puesto dado la frecuencia de una vacante es su fracción
en la terminación. Se promedia por puestos de la misma ordenación. -/
theorem frecuenta {M s : ℕ} (f : Fin M → Prop) [DecidablePred f] (i : Fin M)
    (h : (Finset.univ.filter (fun j => ¬ f j)).card = s) :
    (∑ σ : Equiv.Perm (Fin M), if f (σ i) then (1:ℝ) else 0) =
      (M.factorial:ℝ) * (((M:ℝ)-s)/M) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hf : ((univ.filter f).card:ℝ) = (M:ℝ)-s := by
    have hc := filter_card_add_filter_neg_card_eq_card (s:=univ) f
    rw [h,card_univ,Fintype.card_fin] at hc
    exact eq_sub_of_add_eq (by exact_mod_cast hc)
  have sym (j : Fin M) :
      (∑ σ : Equiv.Perm (Fin M), if f (σ i) then (1:ℝ) else 0) =
        ∑ σ : Equiv.Perm (Fin M), if f (σ j) then (1:ℝ) else 0 := by
    let e : Equiv.Perm (Fin M) ≃ Equiv.Perm (Fin M) :=
      { toFun := fun σ => (Equiv.swap i j).trans σ
        invFun := fun σ => (Equiv.swap i j).trans σ
        left_inv := by intro σ; ext x; simp
        right_inv := by intro σ; ext x; simp }
    rw [← e.sum_comp]
    simp [e]
  have fijo (σ : Equiv.Perm (Fin M)) :
      (∑ j, if f (σ j) then (1:ℝ) else 0) = (M:ℝ)-s := by
    rw [Equiv.sum_comp σ (fun j => if f j then (1:ℝ) else 0),← sum_filter,
      sum_const,nsmul_eq_mul,mul_one,hf]
  rw [← mul_div_assoc,eq_div_iff hm.ne',mul_comm]
  calc
    _ = ∑ j : Fin M, ∑ σ : Equiv.Perm (Fin M), if f (σ j) then (1:ℝ) else 0 := by
      rw [← sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin M))) => sym j),
        sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    _ = _ := by
      rw [sum_comm,sum_congr rfl (fun σ _ => fijo σ),sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_perm,Fintype.card_fin]

end
end ReinasTramo
