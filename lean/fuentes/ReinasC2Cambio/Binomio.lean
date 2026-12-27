import ReinasC2Radios.Traslado
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! El binomio por posiciones de una palabra. Se conserva la multiplicidad
de los sitios repetidos en los dos bloques de la palabra. -/
namespace ReinasC2Cambio.Binomio
open ReinasC2Radios.Traslado
open ReinasEmpareja.Local (Sitio)
open Finset
open scoped Classical
noncomputable section

variable {s r l j : ℕ}

private def mezcla (u : Origen s) (y z : Punto s) (l j : ℕ) : ℝ :=
  ∑ i : Fin l → Sitio s, ∑ k : Fin j → Sitio s,
    u (l+j) (Fin.append i k) * ((∏ t, z (i t)) * ∏ t, y (k t))

/-- Al agrupar primero las posiciones de A, la suma sólo depende de su tamaño. -/
private theorem porPosiciones (u : Origen s)
    (hs : ∀ r (i : Fin r → Sitio s) (π : Equiv.Perm (Fin r)), u r (i ∘ π) = u r i)
    (y z : Punto s) (A : Finset (Fin r)) (ha : A.card = l) (hr : l+j = r) :
    (∑ i : Fin r → Sitio s, u r i * ((∏ t ∈ A, z (i t)) * ∏ t ∈ univ \ A, y (i t))) =
      mezcla u y z l j := by
  subst r
  have h₁ : Fintype.card {x : Fin (l+j) // x ∈ A} = l := (Fintype.card_coe A).trans ha
  have h₂ : Fintype.card {x : Fin (l+j) // x ∉ A} = j := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A), h₁, Fintype.card_fin, Nat.add_sub_cancel_left]
  let e := (Fintype.equivFinOfCardEq h₁).symm
  let f := (Fintype.equivFinOfCardEq h₂).symm
  let π : Equiv.Perm (Fin (l+j)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.sumCompl (fun x => x ∈ A)))
  have he (t : Fin l) : π (Fin.castAdd j t) = (e t).val := by
    simp only [π, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  have hf (t : Fin j) : π (Fin.natAdd l t) = (f t).val := by
    simp only [π, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  unfold mezcla
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((π.symm.arrowCongr (Equiv.refl (Sitio s))).trans
    (Fin.appendEquiv l j).symm) _ _ ?_
  intro i
  change u (l+j) i * _ = u (l+j) (Fin.append
    (fun t => (i ∘ π) (Fin.castAdd j t)) (fun t => (i ∘ π) (Fin.natAdd l t))) *
    ((∏ t : Fin l, z (i (π (Fin.castAdd j t)))) * ∏ t : Fin j, y (i (π (Fin.natAdd l t))))
  rw [Fin.append_castAdd_natAdd, hs]
  congr 1
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_subtype (p := (· ∈ A)) A (fun _ => Iff.rfl)]
    exact (Fintype.prod_equiv e _ _ fun t => by rw [he]).symm
  · rw [Finset.prod_subtype (p := (· ∉ A)) (univ \ A) (by simp)]
    exact (Fintype.prod_equiv f _ _ fun t => by rw [hf]).symm

/-- Expansión exacta del grado r, con j posiciones en y y l en z.
Vale también cuando uno o ambos bloques están vacíos. -/
theorem binomio (u : Origen s)
    (hs : ∀ r (i : Fin r → Sitio s) (π : Equiv.Perm (Fin r)), u r (i ∘ π) = u r i)
    (y z : Punto s) (r : ℕ) :
    (∑ i : Fin r → Sitio s, u r i * ∏ j, (y+z) (i j)) =
      ∑ q ∈ Finset.antidiagonal r, ∑ i : Fin q.1 → Sitio s,
        termino u (esc y) q.1 i q.2 ∅ * ∏ j, z (i j) := by
  have hp (i : Fin r → Sitio s) :
      (∏ t, (y+z) (i t)) = ∑ A ∈ (univ : Finset (Fin r)).powerset,
        (∏ t ∈ A, z (i t)) * ∏ t ∈ univ \ A, y (i t) := by
    rw [add_comm y z]
    exact Finset.prod_add (fun t => z (i t)) (fun t => y (i t)) univ
  simp only [hp, mul_sum]
  rw [sum_comm]
  trans ∑ A ∈ (univ : Finset (Fin r)).powerset, mezcla u y z A.card (r-A.card)
  · refine sum_congr rfl fun A _ => porPosiciones u hs y z A rfl (Nat.add_sub_of_le ?_)
    simpa using A.card_le_univ
  rw [Finset.sum_powerset_apply_card (fun l => mezcla u y z l (r-l)), card_univ,
    Fintype.card_fin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun l hl => ?_
  have hle : l ≤ r := Nat.le_of_lt_succ (mem_range.mp hl)
  have hc : r.choose l = (l+(r-l)).choose (r-l) := by
    rw [Nat.add_sub_of_le hle, Nat.choose_symm hle]
  simp only [nsmul_eq_mul, hc, mezcla, termino, esc, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

end
end ReinasC2Cambio.Binomio
