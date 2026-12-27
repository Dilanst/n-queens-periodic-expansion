import ReinasTramo.Entropia

/-!
# Intercambio de los pagos por prefijo

Se pesa cada historia por el inverso de la multiplicidad en el hijo.
Al sumar primero dentro del mismo prefijo y luego por el átomo observado,
toda fibra no vacía paga el peso del átomo exactamente una vez.
-/

namespace ReinasTramo
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem intercambio {α β γ : Type} (T : Finset α) (E : Finset β) (i : ℕ)
    (a : α → β) (u : β → ℝ) (g : α → γ) (d : α → ℕ → ℝ)
    (libre : α → β → Prop) [DecidableEq β] [DecidableEq γ]
    [∀ x, DecidablePred (libre x)]
    (hu : ∀ e ∈ E, 0 ≤ u e) (ha : ∀ y ∈ T, a y ∈ E)
    (hl : ∀ x ∈ T, ∀ y ∈ T, g y = g x → libre x (a y))
    (hdp : ∀ x ∈ T, d x (i+1) = ((T.filter (fun y => g y = g x)).card:ℝ))
    (hd : ∀ x ∈ T, d x i = ((T.filter (fun y => g y = g x ∧ a y = a x)).card:ℝ)) :
    (∑ x ∈ T, pago i (u (a x)) (d x))*((i:ℝ)+1) ≤
      ∑ x ∈ T, ∑ e ∈ E, u e * (if libre x e then 1 else 0) := by
  have decomp (y : α) (hy : y ∈ T) :
      pago i (u (a y)) (d y) * ((i:ℝ)+1) =
        ∑ x ∈ T, ∑ e ∈ E, if g y = g x ∧ a y = e then u e / d y i else 0 := by
    calc
      _ = ∑ x ∈ T, if g x = g y then u (a y) / d y i else 0 := by
        unfold pago
        rw [div_mul_cancel₀ _ (by positivity), hdp y hy,
          ← sum_filter, sum_const, nsmul_eq_mul]
        ring
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [sum_eq_single_of_mem (a y) (ha y hy)]
        · simp only [and_true,eq_comm (a := g x),eq_self_iff_true]
        · intro e _ he
          exact if_neg (fun h => he h.2.symm)
  rw [sum_mul,sum_congr rfl decomp,sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [← sum_filter]
  let F := T.filter (fun y => g y = g x ∧ a y = e)
  change (∑ y ∈ F, u e / d y i) ≤ _
  by_cases hf : F.Nonempty
  · obtain ⟨y,hy⟩ := hf
    have hy' := mem_filter.mp hy
    have he' : libre x e := hy'.2.2 ▸ hl x hx y hy'.1 hy'.2.1
    have hcard : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
    have hfix (z : α) (hz : z ∈ F) : u e / d z i = u e / (F.card:ℝ) := by
      obtain ⟨ht,hg,ha'⟩ := mem_filter.mp hz
      rw [hd z ht,hg,ha']
    rw [if_pos he',mul_one,sum_congr rfl hfix,sum_const,nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']
  · rw [not_nonempty_iff_eq_empty.mp hf, sum_empty]
    exact mul_nonneg (hu e he) (by split <;> norm_num)

end
end ReinasTramo
