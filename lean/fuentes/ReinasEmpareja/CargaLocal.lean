import ReinasEmpareja.Recorte

namespace ReinasEmpareja.CargaLocal
open Finset ReinasInserta
open Oblicuas (legal libre toca)
open Recorte (masa)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {κ : Type} {D : κ → κ → Prop} {A S : Finset κ} {i j : κ} {q d : ℝ}

def peso (D : κ → κ → Prop) (S : Finset κ) := |diferenciaActiva (legal D) S|

theorem una (hs : Symmetric D) (hi : i ∉ S) :
    peso D (insert i S) ≤ peso D (libre D i S) + peso D S := by
  unfold peso
  rw [Oblicuas.recurrencia hs hi]
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sub_zero,zero_sub] using
    (abs_sub_le ((-1:ℝ)^(toca D i S).card * diferenciaActiva (legal D) (libre D i S)) 0
      (diferenciaActiva (legal D) S))

theorem dos (hs : Symmetric D) (hi : i ∉ insert j S) (hj : j ∉ S) (he : D i j) :
    peso D (insert i (insert j S)) ≤
      peso D (libre D i S) + (peso D (libre D j S) + peso D S) := by
  have e : libre D i (insert j S) = libre D i S := by simp [libre,filter_insert,he]
  exact (una hs hi).trans (by rw [e]; exact add_le_add le_rfl (una hs hj))

theorem todos (hs : Symmetric D) (hi : i ∉ S) (hS : S ⊆ A) :
    peso D (insert i S) ≤ ∑ j ∈ toca D i A, if j ∈ S then peso D (insert i S) else 0 := by
  by_cases h : ∀ j ∈ S, ¬D i j
  · simp only [peso,Oblicuas.aislada hs hi h,abs_zero,ite_self,sum_const_zero,le_refl]
  push_neg at h
  obtain ⟨j,hj,hd⟩ := h
  have hj' : j ∈ toca D i A := mem_filter.mpr ⟨hS hj,hd⟩
  have h0 : 0 ≤ peso D (insert i S) := abs_nonneg _
  simpa only [if_pos hj] using single_le_sum
    (f:=fun a => if a ∈ S then peso D (insert i S) else 0)
    (fun a _ => by dsimp only; split <;> simp [h0]) hj'

theorem expone (hq : 0 ≤ q) {l : ℕ} (h : (l:ℝ) ≤ d) :
    (1+q)^l ≤ Real.exp (d*q) := by
  calc
    _ ≤ Real.exp q ^ l := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp q) _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hq)

theorem restringe (D : κ → κ → Prop) (hq : 0 ≤ q) (B : Finset κ)
    (hsub : B ⊆ A) (hb : ((toca D i A).card:ℝ) ≤ d) :
    (∑ T ∈ B.powerset, q^T.card * peso D (libre D i T)) ≤ Real.exp (d*q) * masa D q A := by
  have hk : toca D i B ⊆ toca D i A :=
    fun _ h => mem_filter.mpr ⟨hsub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  exact (Recorte.cota D hq i B).trans (mul_le_mul
    (expone hq (le_trans (Nat.cast_le.mpr (card_le_card hk)) hb))
    (Recorte.mono D hq hsub) (Recorte.noNeg D hq B) (Real.exp_pos _).le)

def factor (d q : ℝ) := 2 * Real.exp (d*q) + 1

theorem fijado (hs : Symmetric D) (hq : 0 ≤ q) (hi : i ∉ A) (hj : j ∈ toca D i A)
    (bi : ((toca D i A).card:ℝ) ≤ d) (bj : ((toca D j A).card:ℝ) ≤ d) :
    (∑ S ∈ A.powerset, q^(S.card+1) * (if j ∈ S then peso D (insert i S) else 0)) ≤
    q^2 * (factor d q * masa D q A) := by
  obtain ⟨hjA,hd⟩ := mem_filter.mp hj
  let B := A.erase j
  have hb : B ⊆ A := erase_subset j A
  have h0 : j ∉ B := not_mem_erase _ _
  have he : insert j B = A := insert_erase hjA
  calc
    _ = ∑ T ∈ B.powerset, q^2 * (q^T.card * peso D (insert i (insert j T))) := by
      conv_lhs => rw [← he,sum_powerset_insert h0]
      rw [sum_eq_zero (fun T ht => by rw [if_neg (show j ∉ T from fun e => h0 (mem_powerset.mp ht e)),mul_zero]),zero_add]
      refine sum_congr rfl fun T ht => ?_
      rw [card_insert_of_not_mem (show j ∉ T from fun e => h0 (mem_powerset.mp ht e)),if_pos (mem_insert_self _ _),pow_succ,pow_succ]
      ring
    _ ≤ ∑ T ∈ B.powerset, q^2 * (q^T.card * (peso D (libre D i T) + (peso D (libre D j T) + peso D T))) := by
      refine sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (pow_nonneg hq _)) (sq_nonneg _)
      have hT := mem_powerset.mp ht
      apply dos hs _ (fun e => h0 (hT e)) hd
      intro h
      rcases mem_insert.mp h with rfl|h
      · exact hi hjA
      · exact hi (hb (hT h))
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simp only [mul_add,sum_add_distrib]
      exact (add_le_add (restringe D hq B hb bi)
        (add_le_add (restringe D hq B hb bj) (Recorte.mono D hq hb))).trans
        (by unfold factor; exact le_of_eq (by ring))

def coste (d q : ℝ) := d * (q^2 * factor d q)

def grado (D : κ → κ → Prop) (A : Finset κ) (d : ℝ) : Prop :=
  ∀ i ∈ A, ((toca D i A).card:ℝ) ≤ d

theorem menor {B : Finset κ} (h : grado D A d) (hb : B ⊆ A) : grado D B d := by
  intro a ha
  have hf : toca D a B ⊆ toca D a A := fun _ hj =>
    mem_filter.mpr ⟨hb (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  exact (Nat.cast_le.mpr (card_le_card hf)).trans (h a (hb ha))

theorem paso (hs : Symmetric D) (hq : 0 ≤ q) (hi : i ∉ A) (hg : grado D (insert i A) d) :
    masa D q (insert i A) ≤ (1 + coste d q) * masa D q A := by
  have g (j : κ) (hj : j ∈ insert i A) : ((toca D j A).card:ℝ) ≤ d := by
    have h : toca D j A ⊆ toca D j (insert i A) := fun _ hx =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (Nat.cast_le.mpr (card_le_card h)).trans (hg j hj)
  have gi := g i (mem_insert_self _ _)
  rw [add_mul,one_mul]
  unfold masa
  rw [sum_powerset_insert hi]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ S ∈ A.powerset, ∑ j ∈ toca D i A,
        q^(S.card+1) * (if j ∈ S then peso D (insert i S) else 0) := by
      refine sum_le_sum fun S ht => ?_
      have hS := mem_powerset.mp ht
      have hn : i ∉ S := fun h => hi (hS h)
      rw [card_insert_of_not_mem hn,← mul_sum]
      exact mul_le_mul_of_nonneg_left (todos hs hn hS) (pow_nonneg hq _)
    _ ≤ ∑ _j ∈ toca D i A, q^2 * (factor d q * masa D q A) := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => fijado hs hq hi hj gi (g j (mem_insert_of_mem (mem_filter.mp hj).1))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      change _ ≤ coste d q * masa D q A
      unfold coste
      rw [mul_assoc d,mul_assoc (q^2)]
      have hx : 0 ≤ factor d q := by unfold factor; positivity
      have hy := Recorte.noNeg D hq A
      exact mul_le_mul_of_nonneg_right gi (by positivity)

theorem finita (hs : Symmetric D) (hq : 0 ≤ q) (hd : 0 ≤ d) (hg : grado D A d) :
    masa D q A ≤ (1 + coste d q)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [Recorte.vacio]
  | @insert i A hi ih =>
    rw [card_insert_of_not_mem hi,pow_succ']
    exact (paso hs hq hi hg).trans (mul_le_mul_of_nonneg_left
      (ih (menor hg (subset_insert _ _))) (by unfold coste factor; positivity))

theorem uniforme (hs : Symmetric D) (hq : 0 ≤ q) (hd : 0 ≤ d) (hg : grado D A d) :
    masa D q A ≤ Real.exp ((A.card:ℝ) * coste d q) :=
  (finita hs hq hd hg).trans (expone (by unfold coste factor; positivity) le_rfl)

end
end ReinasEmpareja.CargaLocal
