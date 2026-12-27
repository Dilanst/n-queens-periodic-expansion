import ReinasTerna.Relativa

/-! Parte de la tercera activación que ya tiene dos factores inversos.
En el residuo se mantienen las dos covarianzas dentro de una misma resta. -/
namespace ReinasTerna.Variacion
open Finset ReinasExtraccion ReinasEmpareja ReinasNexos
open ReinasEmpareja.Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A T U V W : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ} {L C σ K α : ℝ} {x : Sitio s}

open Relativa

def tercera (P : Finset (Sitio s) → ℝ) (U V W : Finset (Sitio s)) :=
  P (U ∪ V ∪ W) - P (U ∪ V) * P W - P (U ∪ W) * P V - P (V ∪ W) * P U +
    2 * P U * P V * P W

def cambio (P : Finset (Sitio s) → ℝ) (U V W : Finset (Sitio s)) :=
  P (U ∪ V ∪ W) - P (W ∪ U) * P (W ∪ V) / P W - P W * (P (U ∪ V) - P U * P V)

theorem nula (h : Ley M P L C) (hd : Disjoint W V) (he : ejesLibres (W ∪ V))
    (hl : L*(W ∪ V).card ≤ (s:ℝ)) (hw : P W = 0) : P (W ∪ V) = 0 := by
  have hu := domina h hd he hl
  rw [hw,zero_mul] at hu
  exact le_antisymm hu (h.masas _)

theorem identidad (hn : P W = 0 → P (W ∪ U) = 0 ∧ P (W ∪ V) = 0) :
    tercera P U V W - cambio P U V W =
      (P (W ∪ U) - P W * P U) * (P (W ∪ V) - P W * P V) / P W := by
  unfold tercera cambio
  rw [union_comm U W,union_comm V W]
  by_cases hz : P W = 0
  · rw [(hn hz).1,(hn hz).2,hz]
    simp
  field_simp
  <;> ring

theorem divide {w x y a b : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ w * a) (hy : |y| ≤ w * b) :
    |x*y/w| ≤ w * a * b := by
  rcases hw.eq_or_lt with hh|hh
  · subst w
    simp
  rw [abs_div,abs_mul,abs_of_pos hh]
  apply (div_le_iff₀ hh).mpr
  exact (mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hw ha)).trans_eq (by ring)

theorem segunda (h : Ley M P L C) (hd : Disjoint U V)
    (hw : Disjoint W (U ∪ V)) (he : ejesLibres (U ∪ V ∪ W))
    (hl : L*(U ∪ V ∪ W).card ≤ (s:ℝ)) :
    |tercera P U V W - cambio P U V W| ≤
      (L/s)^2 * (32*C/s)^(U ∪ V ∪ W).card := by
  let m := (U ∪ V ∪ W).card
  let a := L*m/s
  let b := 2*C/s
  have hp := h.pos
  have hs := h.tam
  have hc := h.techo
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one hs).mpr hl
  have hb : 0 ≤ b := by unfold b; positivity
  have hub : W ⊆ U ∪ V ∪ W := subset_union_right
  have du := hw.mono_right (show U ⊆ U ∪ V from subset_union_left)
  have dv := hw.mono_right (show V ⊆ U ∪ V from subset_union_right)
  have hh (S : Finset (Sitio s)) (hsub : S ⊆ U ∪ V ∪ W) : L*S.card ≤ L*m :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hp.le
  have subu : W ∪ U ⊆ U ∪ V ∪ W :=
    union_subset hub (subset_union_left.trans subset_union_left)
  have subv : W ∪ V ⊆ U ∪ V ∪ W :=
    union_subset hub (subset_union_right.trans subset_union_left)
  have eu := DosGrupos.restringe he subu
  have ev := DosGrupos.restringe he subv
  rw [identidad (fun hz => ⟨nula h du eu ((hh _ subu).trans hl) hz,
    nula h dv ev ((hh _ subv).trans hl) hz⟩)]
  have aux (S : Finset (Sitio s)) (d : Disjoint W S) (sub : W ∪ S ⊆ U ∪ V ∪ W) :
      |P (W ∪ S) - P W * P S| ≤ P W * ((m:ℝ) * a * b^S.card) := by
    have ht : (S.card:ℝ) ≤ m := Nat.cast_le.mpr
      (card_le_card (subset_union_right.trans sub))
    refine (compara h ha ha' d (DosGrupos.restringe he sub)
      (div_le_div_of_nonneg_right (hh _ sub) hs.le)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (h.masas _)) ha) (pow_nonneg hb _)
  have hW : P W ≤ b^W.card := by
    simpa only [empty_union,h.inicio,one_mul] using
      (domina h (U:=∅) (V:=W) (by simp) (by simpa using DosGrupos.restringe he hub)
        (by simpa using (hh _ hub).trans hl))
  have hpow : (m:ℝ) ≤ (2:ℝ)^m := by
    have h' (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith only [ih,show 0 ≤ (n:ℝ) by positivity]
    linarith only [h' m]
  have heq : W.card + U.card + V.card = m := by
    unfold m
    rw [card_union_of_disjoint hw.symm,card_union_of_disjoint hd]
    omega
  have hid : (32*C/s) = (2:ℝ)^4*b := by unfold b;ring
  calc
    _ ≤ P W * ((m:ℝ)*a*b^U.card) * ((m:ℝ)*a*b^V.card) :=
        divide (h.masas _) (by positivity) (by positivity) (aux U du subu) (aux V dv subv)
    _ ≤ b^W.card * ((m:ℝ)*a*b^U.card) * ((m:ℝ)*a*b^V.card) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) (by positivity)
    _ = (L/s)^2 * (m:ℝ)^4 * b^m := by
        have hh' : b^m = b^W.card * b^U.card * b^V.card := by rw [← heq,pow_add,pow_add]
        rw [hh']
        unfold a
        ring
    _ ≤ (L/s)^2 * ((2:ℝ)^m)^4 * b^m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hpow 4) (by positivity)) (by positivity)
    _ = _ := by
        change _ = (L/s)^2 * (32*C/s)^m
        rw [hid,mul_pow ((2:ℝ)^4) b,← pow_mul,← pow_mul,Nat.mul_comm m 4,mul_assoc]

end
end ReinasTerna.Variacion
