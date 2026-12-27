import ReinasEmpareja

/-! B6. Extracción de una potencia por las interacciones que conectan
los grupos de una prescripción. Se permite restringir la suma a una
subfamilia arbitraria, sin condiciones sobre el signo de los pesos. -/
namespace ReinasNexos.Hiper
open Finset ReinasEmpareja
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1900

/-- La dilatación se introduce dentro de la exponencial. -/
theorem dilata {a : ℝ} (ha : 1 ≤ a) (w : ℝ) :
    1 + a * |Real.exp w - 1| ≤ Real.exp (|w| * a) := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hw)),abs_of_nonneg hw]
    have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hx
    have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha)
    have h₂ := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (w * (a-1))) (Real.exp_pos w).le
    rw [← Real.exp_add,show w + w * (a-1) = w * a by ring] at h₂
    linarith only [h₁,h₂]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hw)),abs_of_nonpos hw]
    have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp w)
      (show 0 ≤ a by linarith)
    linarith only [hx,Real.add_one_le_exp (-w * a)]

variable {ι : Type*} {Γ : Finset ι} {A : Finset (Finset ι)}
    {W : ι → ℝ} {r : ι → ℕ} {R b : ℝ} {k : ℕ}

/-- El mínimo de la suma de rangos en cada término se extrae antes
de completar el producto sobre todas las interacciones. -/
theorem cota (hR : 1 ≤ R) (hb : (∑ i ∈ Γ, |W i| * R^(r i)) ≤ b)
    (hA : A ⊆ Γ.powerset) (hk : ∀ S ∈ A, k ≤ ∑ i ∈ S, r i) :
    R^k * |∑ S ∈ A, ∏ i ∈ S, (Real.exp (W i) - 1)| ≤ Real.exp b := by
  let p (i : ι) := R^(r i) * |Real.exp (W i) - 1|
  have h₀ : 0 ≤ R := by linarith
  have hp (i) : 0 ≤ p i := mul_nonneg (pow_nonneg h₀ _) (abs_nonneg _)
  calc
    _ ≤ R^k * ∑ S ∈ A, |∏ i ∈ S, (Real.exp (W i) - 1)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg h₀ _)
    _ ≤ ∑ S ∈ A, ∏ i ∈ S, p i := by
      rw [mul_sum]
      refine sum_le_sum fun S hS => ?_
      unfold p
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,← abs_prod]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (hk S hS)) (abs_nonneg _)
    _ ≤ ∑ S ∈ Γ.powerset, ∏ i ∈ S, p i :=
      sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => prod_nonneg fun i _ => hp i)
    _ = ∏ i ∈ Γ, (1 + p i) := (prod_one_add Γ).symm
    _ ≤ ∏ i ∈ Γ, Real.exp (|W i| * R^(r i)) :=
      prod_le_prod (fun i _ => add_nonneg zero_le_one (hp i))
        (fun i _ => dilata (one_le_pow₀ hR) (W i))
    _ ≤ Real.exp b := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hb

variable {κ : Type} {I : ι → Finset κ} {S : Finset ι} {H : Finset κ}

/-- Dos vértices están unidos si pertenecen a la misma hiperarista
de la familia elegida. -/
def comun (I : ι → Finset κ) (S : Finset ι) (x y : κ) : Prop :=
  ∃ i ∈ S, x ∈ I i ∧ y ∈ I i

/-- Desde un vértice inicial, cada hiperarista que cruza la frontera
aporta a lo sumo su tamaño menos uno. No se exige que I i esté en H. -/
theorem rango (hc : Bosque.conexa (comun I S) H) :
    H.card - 1 ≤ ∑ i ∈ S, ((I i).card - 1) := by
  have aux (F : Finset ι) (B : Finset κ) (hb : B ⊆ H) (hn : B.Nonempty)
      (hu : ∀ i ∈ S, i ∉ F → I i ∩ H ⊆ B) :
      H.card ≤ B.card + ∑ i ∈ F, ((I i).card - 1) := by
    induction' F using Finset.strongInductionOn with F ih generalizing B
    by_cases he : B = H
    · rw [he]; exact Nat.le_add_right _ _
    obtain ⟨a,ha,x,hx,i,hi,ha',hx'⟩ := hc B hb hn he
    obtain ⟨haH,haB⟩ := mem_sdiff.mp ha
    have hif : i ∈ F := by
      by_contra h
      exact haB (hu i hi h (mem_inter.mpr ⟨ha',haH⟩))
    have hu' : ∀ j ∈ S, j ∉ F.erase i → I j ∩ H ⊆ B ∪ (I i ∩ H) := by
      intro j hj h
      by_cases hj' : j = i
      · subst j
        exact subset_union_right
      · exact (hu j hj (fun hjF => h (mem_erase.mpr ⟨hj',hjF⟩))).trans subset_union_left
    have hl := ih (F.erase i) (erase_ssubset hif) (B ∪ (I i ∩ H))
      (union_subset hb inter_subset_right) (hn.mono subset_union_left) hu'
    have h1 := card_union_add_card_inter B (I i ∩ H)
    have h2 : (I i ∩ H).card ≤ (I i).card := card_le_card inter_subset_left
    have h3 : 0 < (B ∩ (I i ∩ H)).card :=
      card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_inter.mpr ⟨hx',hb hx⟩⟩⟩
    rw [← add_sum_erase _ _ hif]
    omega
  rcases H.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  have h := aux S {a} (singleton_subset_iff.mpr ha) (singleton_nonempty _)
    (fun i hi hno => (hno hi).elim)
  rw [card_singleton] at h
  omega

theorem conectadas (hR : 1 ≤ R)
    (hb : (∑ i ∈ Γ, |W i| * R^((I i).card - 1)) ≤ b)
    (hA : A ⊆ Γ.powerset) (hc : ∀ S ∈ A, Bosque.conexa (comun I S) H) :
    R^(H.card - 1) * |∑ S ∈ A, ∏ i ∈ S, (Real.exp (W i) - 1)| ≤ Real.exp b :=
  cota (r:=fun i => (I i).card - 1) hR hb hA (fun S hS => rango (hc S hS))

variable {s L t C v z : ℝ} {h m : ℕ}

/-- Con radio s/(Lh), el coste h^m se absorbe en m! exp(h). -/
theorem escalar (ht : 0 < t) (hL : 0 < L) (hh : 0 < h) (hs : L*h ≤ s)
    (hp : (s/(L*h))^m * |z| ≤ Real.exp (C*h))
    (hv : |v| ≤ (t/s)^h * |z|) :
    |v| ≤ (m.factorial:ℝ) * (L/s)^m * (t*Real.exp (C+1)/s)^h := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hs' : 0 < s := (mul_pos hL hh').trans_le hs
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (h:ℝ) hh'.le m)
  have hi : L/s*h * (s/(L*h)) = 1 := by
    rw [show L/s*h = L*h/s by ring,div_mul_div_cancel₀ hs'.ne',div_self (mul_pos hL hh').ne']
  have hz : |z| ≤ (L/s*h)^m * Real.exp (C*h) := by
    calc
      _ = (L/s*h)^m * ((s/(L*h))^m * |z|) := by
        rw [← mul_assoc,← mul_pow,hi,one_pow,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have he : Real.exp (C*h) * Real.exp h = Real.exp (C+1)^h := by
    rw [← Real.exp_add,← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ (t/s)^h * ((L/s*h)^m * Real.exp (C*h)) :=
      hv.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = ((t/s)^h * (L/s)^m * Real.exp (C*h)) * (h:ℝ)^m := by
      rw [mul_pow (L/s) (h:ℝ)]
      ring
    _ ≤ ((t/s)^h * (L/s)^m * Real.exp (C*h)) * (Real.exp h * m.factorial) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [show t*Real.exp (C+1)/s = t/s * Real.exp (C+1) by ring,
        mul_pow (t/s) (Real.exp (C+1)),← he]
      ring

/-- Cota factorial para una suma restringida a familias que conectan H. -/
theorem precio (ht : 0 < t) (hL : 0 < L) (hh : 0 < h) (hs : L*h ≤ s)
    (hb : (∑ i ∈ Γ, |W i| * (s/(L*h))^((I i).card - 1)) ≤ C*h)
    (hA : A ⊆ Γ.powerset) (hc : ∀ S ∈ A, Bosque.conexa (comun I S) H)
    (hv : |v| ≤ (t/s)^h * |∑ S ∈ A, ∏ i ∈ S, (Real.exp (W i) - 1)|) :
    |v| ≤ ((H.card-1).factorial:ℝ) * (L/s)^(H.card-1) * (t*Real.exp (C+1)/s)^h := by
  have hp : 0 < L*h := mul_pos hL (by exact_mod_cast hh)
  have hR : 1 ≤ s/(L*h) := (le_div_iff₀ hp).mpr (by rwa [one_mul])
  exact escalar ht hL hh hs (conectadas hR hb hA hc) hv

end
end ReinasNexos.Hiper
