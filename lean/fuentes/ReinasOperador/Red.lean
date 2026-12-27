import ReinasOperador.EnunciadosRed
import ReinasExistencia.Fibras

namespace ReinasOperador
open ReinasExistencia Finset

theorem prodCota : LeyProdCota := by
  classical
  intro β s f B hB
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hf
    rw [prod_insert hi,abs_mul,card_insert_of_not_mem hi,pow_succ']
    exact mul_le_mul (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj))) (abs_nonneg _) hB

theorem prodCambio : LeyProdCambio := by
  classical
  intro β s f g B ε hB he
  have hb : 0 ≤ B := by linarith
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    intro h
    have h1 := h i (mem_insert_self _ _)
    have h2 := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    have hf := prodCota s f hb (fun j hj => (h2 j hj).1)
    have h3 := ih h2
    have h4 : B^s.card ≤ B*(2*B)^s.card :=
      (pow_le_pow_left₀ hb (show B ≤ 2*B by linarith) _).trans
        (le_mul_of_one_le_left (by positivity) hB)
    rw [prod_insert hi,prod_insert hi,card_insert_of_not_mem hi,pow_succ']
    let F := ∏ k ∈ s, f k
    let G := ∏ k ∈ s, g k
    change |f i * F - g i * G| ≤ _
    rw [show f i * F - g i * G = (f i - g i)*F + g i*(F - G) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h1.2.2 (hf.trans h4) (abs_nonneg F) he)
      (mul_le_mul h1.2.1 h3 (abs_nonneg _) hb)).trans (by apply le_of_eq; ring)

theorem errorRed : LeyErrorRed := by
  intro ι β S s w f g d p N L A B C h n hn hp
  have hx : 0 < (n:ℝ) := by exact_mod_cast hp
  have ha := h.hA
  have hc := h.hC
  have hb : 0 ≤ B := le_trans zero_le_one h.hB
  let v := A*((2*B)^s.card*C)/(n:ℝ)^(p+1)
  have hv : 0 ≤ v := by unfold v; positivity
  have paso (i : ι n) (hi : i ∈ S n) : |red s w f n i - red s w g n i| ≤ v := by
    obtain ⟨hw,hd⟩ := h.entrada n hn hp i hi
    have hh := prodCambio s (f n i) (g n i) h.hB (by positivity) hd
    rw [red,red,← mul_sub,abs_mul]
    exact (mul_le_mul hw hh (abs_nonneg _) ha).trans (by unfold v; apply le_of_eq; ring)
  unfold normalizada
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (pow_pos hx d)]
  apply (div_le_iff₀ (pow_pos hx d)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum paso).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.tam n hn hp) hv).trans
    (by unfold v; apply le_of_eq; ring)

theorem corteRed : LeyCorteRed := by
  intro ι β S s w f g d p N L A B C h a ha
  have hL := h.hL
  have hA := h.hA
  have hB : 0 ≤ B := le_trans zero_le_one h.hB
  have hC := h.hC
  have herr : ErrorO (p+1) (fun n => normalizada S d (red s w f) n -
      normalizada S d (red s w g) n) :=
    ⟨L*(A*((2*B)^s.card*C)), N, by positivity, errorRed h⟩
  refine ⟨ha.1,?_⟩
  simpa only [sub_add_sub_cancel] using sumarError herr ha.2

theorem arbolRed : LeyArbolRed := by
  intro ι β S s w f g d p N L A B C h r hg
  obtain ⟨a,ha⟩ := arbol hg
  exact ⟨a,corteRed h a ha⟩
end ReinasOperador
