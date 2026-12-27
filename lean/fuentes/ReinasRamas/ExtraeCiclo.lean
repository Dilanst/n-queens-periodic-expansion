import ReinasRamas.Colores
import Mathlib.GroupTheory.Perm.Fin

namespace ReinasRamas.Color
open Finset ReinasFibras.Hoja Equiv Equiv.Perm
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {j : ℕ}

/-- Al cerrar el ciclo de x sin pasar por x sólo se pierde un ciclo
    no trivial cuando la órbita original tiene dos elementos. -/
theorem pierdeUno (f : Orden j) (x : Fin j) (hx : f x ≠ x) :
    f.cycleType.card = (swap x (f x) * f).cycleType.card + if f (f x) = x then 1 else 0 := by
  let c := f.cycleOf x
  let b := f * c⁻¹
  have hc : c.IsCycle := isCycle_cycleOf f hx
  have hc0 : c x = f x := cycleOf_apply_self f x
  have hc1 : c (c x) = f (f x) := by rw [hc0]; exact cycleOf_apply_apply_self f x
  have hn : c x ≠ x := by rw [hc0]; exact hx
  have hd : Equiv.Perm.Disjoint c b :=
    (disjoint_mul_inv_of_mem_cycleFactorsFinset
      (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx))).symm
  have hb : c * b = f := by
    rw [hd.commute.eq]
    exact inv_mul_cancel_right f c
  have hs : Equiv.Perm.Disjoint (swap x (c x)) b := by
    intro i
    by_cases hi : i = x
    · subst i
      exact Or.inr ((hd x).resolve_left hn)
    by_cases hi' : i = c x
    · subst i
      exact Or.inr ((hd _).resolve_left (fun he => hn (c.injective he)))
    exact Or.inl (swap_apply_of_ne_of_ne hi hi')
  have hf : f.cycleType = c.cycleType + b.cycleType := by
    exact (congrArg cycleType hb.symm).trans hd.cycleType
  have he : (swap x (f x) * f).cycleType =
      (swap x (c x) * c).cycleType + b.cycleType := by
    rw [← (hs.mul_left hd).cycleType,mul_assoc,hb,hc0]
  have ht := card_cycleType_eq_one.mpr hc
  rw [hf,he,Multiset.card_add,Multiset.card_add,ht]
  by_cases h : f (f x) = x
  · have hv := hc.eq_swap_of_apply_apply_eq_self hn (hc1.trans h)
    have hu : swap x (c x) * c = 1 := by
      calc
        _ = swap x (c x) * swap x (c x) := congrArg (swap x (c x) * ·) hv
        _ = 1 := by ext i; simp
    rw [if_pos h,hu,cycleType_one,Multiset.card_zero]
    omega
  · have hw := hc.swap_mul hn (fun he => h (hc1.symm.trans he))
    rw [if_neg h,card_cycleType_eq_one.mpr hw,add_zero]

def sube (a : Fin (j+1)) (σ : Orden j) : Orden (j+1) :=
  Equiv.Perm.decomposeFin.symm (a,σ)

theorem subeInicio (a : Fin (j+1)) (σ : Orden j) : sube a σ 0 = a :=
  decomposeFin_symm_apply_zero _ _

theorem subeOtro (a : Fin (j+1)) (σ : Orden j) (i : Fin j) :
    sube a σ i.succ = swap 0 a (σ i).succ :=
  decomposeFin_symm_apply_succ _ _ _

theorem subeCero (σ : Orden j) :
    sube 0 σ = σ.extendDomain (finSuccAboveEquiv 0) := by
  apply Equiv.Perm.ext
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [subeInicio]
    exact (σ.extendDomain_apply_not_subtype (finSuccAboveEquiv 0) (by simp)).symm
  | succ i =>
    rw [subeOtro,swap_self]
    simpa only [Equiv.refl_apply,finSuccAboveEquiv_apply,Fin.zero_succAbove] using
      (σ.extendDomain_apply_image (finSuccAboveEquiv 0) i).symm

theorem ciclosCero (σ : Orden j) : (sube 0 σ).cycleType = σ.cycleType := by
  rw [subeCero,cycleType_extendDomain]

theorem retira (a : Fin (j+1)) (σ : Orden j) : swap 0 a * sube a σ = sube 0 σ := by
  apply Equiv.Perm.ext
  intro i
  induction i using Fin.cases with
  | zero => rw [mul_apply,subeInicio,subeInicio,swap_apply_right]
  | succ i => rw [mul_apply,subeOtro,subeOtro,swap_apply_self,swap_self]; rfl

theorem retorno (i : Fin j) (σ : Orden j) :
    sube i.succ σ (sube i.succ σ 0) = 0 ↔ σ i = i := by
  rw [subeInicio,subeOtro]
  by_cases h : σ i = i
  · rw [h,swap_apply_right]
    simp
  rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun e => h (Fin.succ_inj.mp e))]
  simp [h]

theorem ciclosSube (i : Fin j) (σ : Orden j) :
    (sube i.succ σ).cycleType.card = σ.cycleType.card + if σ i = i then 1 else 0 := by
  have he := pierdeUno (sube i.succ σ) 0 (by rw [subeInicio]; exact Fin.succ_ne_zero i)
  simp only [retorno] at he
  rw [subeInicio,retira,ciclosCero] at he
  exact he

/-- La nueva etiqueta elimina el posible punto fijo de i y conserva
    todos los demás puntos fijos. -/
theorem legal (i : Fin j) (σ : Orden j) :
    (∀ x, sube i.succ σ x ≠ x) ↔ ∀ k, σ k = k → k = i := by
  constructor
  · intro h k hk
    by_contra hne
    apply h k.succ
    rw [subeOtro,hk,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun e => hne (Fin.succ_inj.mp e))]
  · intro h x
    induction x using Fin.cases with
    | zero => rw [subeInicio]; exact Fin.succ_ne_zero _
    | succ k =>
      rw [subeOtro]
      by_cases he : σ k = i
      · rw [he,swap_apply_right]
        exact (Fin.succ_ne_zero _).symm
      rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun e => he (Fin.succ_inj.mp e))]
      intro hk
      exact he ((Fin.succ_inj.mp hk).trans (h k (Fin.succ_inj.mp hk)))

end
end ReinasRamas.Color
