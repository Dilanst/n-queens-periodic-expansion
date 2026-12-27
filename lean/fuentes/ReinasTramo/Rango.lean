import RangoDelRevelado
import Mathlib.Logic.Equiv.Fintype

/-!
# Supervivencia en un orden uniforme

El lema de HC2 cuenta subconjuntos. Contar en dos órdenes la pareja
(subconjunto de puestos, permutación) lo transporta a las historias ordenadas.
-/
namespace ReinasTramo
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

private theorem transporteRango {M : ℕ} (T U : Finset (Fin M)) (h : T.card = U.card) :
    ∃ e : Equiv.Perm (Fin M), T.image e = U := by
  let f : {i // i ∈ T} ≃ {i // i ∈ U} :=
    Fintype.equivOfCardEq (by simpa using h)
  refine ⟨f.extendSubtype,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact f.extendSubtype_mem _ hj
  · rw [card_image_of_injective _ f.extendSubtype.injective,h]

private def rotaRango {M : ℕ} (e : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin M) ≃ Equiv.Perm (Fin M) where
  toFun σ := e.trans σ
  invFun σ := e.symm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

private theorem mismaCuenta {M : ℕ} (T U S : Finset (Fin M)) (h : T.card = U.card) :
    (∑ σ : Equiv.Perm (Fin M), if S ⊆ T.image σ then (1:ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin M), if S ⊆ U.image σ then (1:ℝ) else 0 := by
  obtain ⟨e,he⟩ := transporteRango T U h
  rw [← (rotaRango e).sum_comp,← he]
  apply sum_congr rfl
  intro σ _
  rw [image_image]
  rfl

private theorem eventoRango {M : ℕ} (S U : Finset (Fin M)) (σ : Equiv.Perm (Fin M)) :
    S ⊆ U.image σ ↔ S.image σ.symm ⊆ U := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp (h hj)
    simpa using hl
  · intro h i hi
    exact mem_image.mpr ⟨_,h (mem_image_of_mem σ.symm hi),σ.apply_symm_apply i⟩

theorem cuentaRango {M : ℕ} (S : Finset (Fin M)) (k : ℕ) (hk : k ≤ M) :
    (∑ σ : Equiv.Perm (Fin M), if S ⊆ (Finset.univ.filter
      (fun i : Fin M => i.val < k)).image σ then (1:ℝ) else 0) =
      (M.factorial:ℝ) * ((k.descFactorial S.card:ℝ) / M.descFactorial S.card) := by
  let T := univ.filter (fun i : Fin M => i.val < k)
  let A := (univ : Finset (Fin M)).powersetCard k
  let r := (k.descFactorial S.card:ℝ) / M.descFactorial S.card
  have ht : T.card = k := by
    rw [← card_range k]
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro l hl
      have hl' := mem_range.mp hl
      exact ⟨⟨l,hl'.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,hl'⟩,rfl⟩
  have hA : 0 < (A.card:ℝ) := by
    simp only [A,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  have fijo (σ : Equiv.Perm (Fin M)) :
      (∑ U ∈ A, if S ⊆ U.image σ then (1:ℝ) else 0) = (A.card:ℝ)*r := by
    have h := ArticuloA.Revelado.supervivencia_en_un_rango univ (S.image σ.symm)
      (subset_univ _) k (by simpa using hk)
    rw [card_image_of_injective _ σ.symm.injective,card_univ,Fintype.card_fin] at h
    simp only [eventoRango]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_comm]
    apply (div_eq_iff hA.ne').mp
    have hf : 0 < (S.card.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold r
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hf.ne']
    exact h
  apply mul_left_cancel₀ hA.ne'
  calc
    _ = ∑ U ∈ A, ∑ σ : Equiv.Perm (Fin M), if S ⊆ U.image σ then (1:ℝ) else 0 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun U hU => mismaCuenta T U S
        (ht.trans (mem_powersetCard.mp hU).2.symm))
    _ = _ := by
      rw [sum_comm,sum_congr rfl (fun σ _ => fijo σ),sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_perm,Fintype.card_fin]
      unfold r
      ring

end
end ReinasTramo
