import ReinasNexos

/-! Las estimaciones relativas conservan la masa de la condición incluso cuando es cero. -/
namespace ReinasTerna.Relativa
open Finset ReinasExtraccion ReinasEmpareja ReinasNexos
open ReinasEmpareja.Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A T U V W : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ} {L C σ K α : ℝ} {x : Sitio s}

structure Ley (M : Fin s → Fin s → ℝ) (P : Finset (Sitio s) → ℝ) (L C : ℝ) : Prop where
  tam : 0 < (s:ℝ)
  pos : 0 < L
  techo : 0 < C
  sitio : ∀ i j, 0 ≤ M i j ∧ M i j ≤ C/s
  inicio : P ∅ = 1
  masas : ∀ S, 0 ≤ P S
  paso : ∀ {T : Finset (Sitio s)} {x : Sitio s}, x ∉ T → ejesLibres (insert x T) →
    L*((T.card:ℝ)+1) ≤ s →
      |P (insert x T) - M x.1 x.2 * P T| ≤ (L*((T.card:ℝ)+1)/s) * (M x.1 x.2 * P T)

theorem uniforme (hc : 1 ≤ C) (hr : σ < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ {s : ℕ} {M : Fin s → Fin s → ℝ} {A : Finset (Sitio s)}
      {D : Sitio s → Sitio s → Prop} {P : Finset (Sitio s) → ℝ} {α K : ℝ},
      ReinasDiscos.Ancla.Clase M C σ →
      (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
      Cotas A D M P C K α → Ley M P L C := by
  obtain ⟨B,hb,hh⟩ := Poisson.uniforme C hr
  have hc' := zero_lt_one.trans_le hc
  have hL : 0 < Realimenta.escala B C := by unfold Realimenta.escala; positivity
  refine ⟨_,hL,?_⟩
  intro s M A D P α K h hf hg hcot
  obtain ⟨G,he,hz,hb'⟩ := hh h hf hg
  have hm := Intercambia.cota he hz hb'
  refine ⟨Prescribe.tam h,hL,hc',fun i j => ⟨(h.entrada i j).1,Prescribe.entrada h _ _⟩,
    hcot.origen,hcot.noNeg,?_⟩
  intro T x hn ht hs
  have hx : x ∈ insert x T := mem_insert_self _ _
  have hl : T ⊆ insert x T := subset_insert _ _
  have hi : x.1 ∉ T.image Prod.fst := by
    intro hi
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hi
    exact hn ((ht.1 (hl hy) hx hyx) ▸ hy)
  have hj : x.2 ∉ T.image Prod.snd := by
    intro hj
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hj
    exact hn ((ht.2 (hl hy) hx hyx) ▸ hy)
  rw [hcot.ley]
  exact Realimenta.corta h hf hi hj hs hc' hb he hb' hm

theorem positiva (h : Ley M P L C) (e : ejesLibres T) (l : L*T.card < (s:ℝ))
    (hm : ∀ x ∈ T, 0 < M x.1 x.2) : 0 < P T := by
  induction T using Finset.induction_on with
  | empty => rw [h.inicio]; exact one_pos
  | @insert x T hx ih =>
    rw [card_insert_of_not_mem hx,Nat.cast_succ] at l
    have ht := ih (DosGrupos.restringe e (subset_insert _ _))
      (by linarith only [l,h.pos]) (fun y hy => hm y (mem_insert_of_mem hy))
    have hp := mul_pos (hm x (mem_insert_self _ _)) ht
    have hb := (h.paso hx e l.le).trans_lt (mul_lt_of_lt_one_left hp ((div_lt_one h.tam).mpr l))
    linarith only [(abs_lt.mp hb).1]

theorem enMascara {a b : Fin s → ℝ} (h : Ley M P L C) (e : ejesLibres T)
    (l : L*T.card < (s:ℝ)) (ht : T ⊆ A) (he : Escala.Equilibrio A C σ M a b) :
    0 < P T := by
  apply positiva h e l
  intro x hx
  refine lt_of_le_of_ne (h.sitio x.1 x.2).1 ?_
  intro h0
  have hh := he.2.2.2.1 x.1 x.2
  rw [if_pos (ht hx),← h0,mul_zero] at hh
  exact one_ne_zero hh

/-- Un paso bajo el mismo techo de longitud para todos los prefijos. -/
theorem paso (h : Ley M P L C) (hn : x ∉ T) (he : ejesLibres (insert x T))
    {a : ℝ} (ha : L*((T.card:ℝ)+1)/s ≤ a) (hl : a ≤ 1) :
    |P (insert x T) - M x.1 x.2 * P T| ≤ a * (C/s * P T) ∧
    P (insert x T) ≤ (2*C/s) * P T := by
  have hh := (div_le_one h.tam).mp (ha.trans hl)
  have ht := h.masas T
  have hd := h.sitio x.1 x.2
  have hc := mul_le_mul_of_nonneg_right hd.2 ht
  have hp := mul_nonneg hd.1 ht
  have h₁ := h.paso hn he hh
  have hl' : 0 ≤ L*((T.card:ℝ)+1)/s := div_nonneg (mul_nonneg h.pos.le (by positivity)) h.tam.le
  have h₂ := h₁.trans (mul_le_mul ha hc hp (hl'.trans ha))
  refine ⟨h₂,?_⟩
  have h₃ := (le_abs_self _).trans (h₂.trans (mul_le_of_le_one_left (hp.trans hc) hl))
  rw [mul_div_assoc (2:ℝ) C]
  linarith only [h₃,hc]

theorem domina (h : Ley M P L C) (hd : Disjoint U V) (he : ejesLibres (U ∪ V))
    (ht : L*(U ∪ V).card ≤ (s:ℝ)) :
    P (U ∪ V) ≤ P U * (2*C/s)^V.card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V hx ih =>
    obtain ⟨hx',hd'⟩ := disjoint_insert_right.mp hd
    have hn : x ∉ U ∪ V := by simp [hx,hx']
    rw [union_insert] at he ht ⊢
    rw [card_insert_of_not_mem hn,Nat.cast_succ] at ht
    have hv := ih hd' (DosGrupos.restringe he (subset_insert _ _)) (by linarith only [ht,h.pos])
    have hco := h.techo
    rw [card_insert_of_not_mem hx,pow_succ]
    refine (paso h hn he le_rfl ((div_le_one h.tam).mpr ht)).2.trans ?_
    exact (mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*C/s by positivity)).trans_eq (by ring)

theorem compara (h : Ley M P L C) {a : ℝ} (ha : 0 ≤ a) (hl : a ≤ 1)
    (hd : Disjoint U V) (he : ejesLibres (U ∪ V)) (ht : L*(U ∪ V).card/(s:ℝ) ≤ a) :
    |P (U ∪ V) - P U * P V| ≤ P U * (V.card:ℝ) * a * (2*C/s)^V.card := by
  have hc := h.techo
  have hs := h.tam
  have hu := h.masas U
  induction V using Finset.induction_on with
  | empty => simp [h.inicio]
  | @insert x V hx ih =>
    obtain ⟨hx',hd'⟩ := disjoint_insert_right.mp hd
    have hn : x ∉ U ∪ V := by simp [hx,hx']
    rw [union_insert] at he ht ⊢
    rw [card_insert_of_not_mem hn,Nat.cast_succ] at ht
    have h₁ := (div_le_iff₀ hs).mp ht
    have he' := DosGrupos.restringe he (subset_insert _ _)
    have hv := (div_le_iff₀ hs).mpr (show L*(U ∪ V).card ≤ a*s by linarith only [h₁,h.pos])
    have hw := (div_le_one hs).mp (hv.trans hl)
    have hsub : V ⊆ U ∪ V := subset_union_right
    have hV : (V.card:ℝ) ≤ ((U ∪ V).card:ℝ) := by exact_mod_cast card_le_card hsub
    have hm := mul_le_mul_of_nonneg_left hV h.pos.le
    have ha₁ := (paso h hn he ht hl).1
    have ha₂ := (paso h hx (DosGrupos.restringe he (insert_subset_insert x hsub))
      ((div_le_iff₀ hs).mpr (by linarith only [h₁,hm])) hl).1
    have hUV := domina h hd' he' hw
    have h0 : P V ≤ (2*C/s)^V.card := by
      have hv' : L*V.card ≤ (s:ℝ) := hm.trans hw
      simpa only [empty_union,h.inicio,one_mul] using
        (domina h (U:=∅) (V:=V) (by simp) (by simpa using DosGrupos.restringe he' hsub)
          (by simpa using hv'))
    have hD : |M x.1 x.2| ≤ C/s := by
      rw [abs_of_nonneg (h.sitio _ _).1];exact (h.sitio _ _).2
    have hfac : 0 ≤ a*(C/s) := by positivity
    have hi := ih hd' he' hv
    have hf := DosGrupos.compara (P (insert x (U ∪ V))) (P (U ∪ V))
      (P (insert x V)) (P V) (P U) (M x.1 x.2)
    rw [abs_of_nonneg hu] at hf
    rw [card_insert_of_not_mem hx,Nat.cast_succ,pow_succ]
    rw [← mul_assoc] at ha₁ ha₂
    refine hf.trans ((add_le_add (add_le_add
      (ha₁.trans (mul_le_mul_of_nonneg_left hUV hfac))
      (mul_le_mul_of_nonneg_left (ha₂.trans (mul_le_mul_of_nonneg_left h0 hfac)) hu))
      (mul_le_mul hD hi (abs_nonneg _) (by positivity))).trans ?_)
    have hslack : 0 ≤ P U * (V.card:ℝ) * a * (2*C/s)^V.card * (C/s) := by positivity
    simp only [mul_div_assoc (2:ℝ) C] at hslack ⊢
    linarith only [hslack]

end
end ReinasTerna.Relativa
