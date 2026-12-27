import EnsamblaFilas

/-! Propiedades generales del funcional de emparejamientos: cambio de anillo con cambio de escala de los
puertos, integración por partes sobre un conjunto cualquiera de puertos y unicidad de la recurrencia. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α R R' : Type} [CommRing R] [CommRing R']

theorem hafNada (Q : α → α → R) : haf Q [] = 1 := by rw [haf]

theorem hafAbre (Q : α → α → R) (p : α) (l : List α) :
    haf Q (p :: l) = ∑ i : Fin l.length, Q p (l.get i) * haf Q (l.eraseIdx i) := by rw [haf]

theorem quitaUno (w : α → R) (l : List α) (i : Fin l.length) :
    w (l.get i) * ((l.eraseIdx i).map w).prod = (l.map w).prod := by
  have h := (List.getElem_cons_eraseIdx_perm i.isLt).map w
  have e := h.prod_eq
  rwa [List.map_cons,List.prod_cons] at e

/-- Cambio de anillo y de escala. Sólo se pide la igualdad en los puertos de la lista. -/
theorem hafCambia (f : R →+* R') (w : α → R') (Q : α → α → R) (Q' : α → α → R') (n : ℕ) :
    ∀ l : List α, l.length = n → (∀ p ∈ l, ∀ q ∈ l, f (Q p q) = w p * w q * Q' p q) →
      f (haf Q l) = (l.map w).prod * haf Q' l := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl h
    cases l with
    | nil => simp [hafNada]
    | cons p l =>
      rw [hafAbre,hafAbre,map_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hs (q : α) (hq : q ∈ l.eraseIdx i) : q ∈ l := (List.eraseIdx_sublist l i).subset hq
      rw [map_mul,h p (by simp) _ (List.mem_cons_of_mem _ (List.get_mem l i)),
        ih (l.eraseIdx i).length (by
          have := List.length_eraseIdx_le l i
          simp only [List.length_cons] at hl
          omega) _ rfl
          (fun a ha b hb => h a (List.mem_cons_of_mem _ (hs a ha)) b (List.mem_cons_of_mem _ (hs b hb))),
        List.map_cons,List.prod_cons,← quitaUno w l i]
      ring

/-- El funcional como aplicación lineal. -/
def gaussL (Q : α → α → R) : MvPolynomial α R →ₗ[R] R where
  toFun := gauss Q
  map_add' := gaussMas Q
  map_smul' c F := by rw [MvPolynomial.smul_eq_C_mul,gaussEscala]; rfl

theorem gaussC (Q : α → α → R) (c : R) (F : MvPolynomial α R) :
    gaussL Q (C c * F) = c * gaussL Q F := gaussEscala Q c F

theorem gauss1 (Q : α → α → R) : gaussL Q 1 = 1 := gaussUno Q

theorem gaussMonomio (Q : α → α → R) (m : α →₀ ℕ) (c : R) :
    gaussL Q (monomial m c) = c * haf Q (Finsupp.toMultiset m).toList :=
  (Finsupp.sum_single_index (h:=fun m c => c * haf Q (Finsupp.toMultiset m).toList) (zero_mul _) :)

theorem productoLista {A : Type} [CommMonoid A] (w : α → A) (m : α →₀ ℕ) :
    ((Finsupp.toMultiset m).toList.map w).prod = m.prod fun p k => w p ^ k := by
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList,Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset,Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- Cambio de anillo con los puertos multiplicados por los pesos w. -/
def lleva (f : R →+* R') (w : α → R') : MvPolynomial α R →+* MvPolynomial α R' :=
  eval₂Hom (C.comp f) (fun p => C (w p) * X p)

theorem llevaC (f : R →+* R') (w : α → R') (c : R) : lleva f w (C c) = C (f c) := eval₂Hom_C _ _ _
theorem llevaX (f : R →+* R') (w : α → R') (p : α) : lleva f w (X p) = C (w p) * X p := eval₂Hom_X' _ _ _

theorem cambia (f : R →+* R') (w : α → R') {Q : α → α → R} {Q' : α → α → R'}
    (h : ∀ p q, f (Q p q) = w p * w q * Q' p q) (F : MvPolynomial α R) :
    f (gaussL Q F) = gaussL Q' (lleva f w F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : lleva f w (monomial m c) = C (f c * m.prod fun p k => w p ^ k) * monomial m 1 := by
      have hm : (monomial m (1:R') : MvPolynomial α R') = m.prod fun p k => X p ^ k := by
        rw [monomial_eq,C_1,one_mul]
      rw [lleva,coe_eval₂Hom,eval₂_monomial,hm,C_mul,map_finsuppProd,mul_assoc,← Finsupp.prod_mul]
      simp only [mul_pow,map_pow,RingHom.comp_apply]
    rw [gaussMonomio,e,gaussC,gaussMonomio,one_mul,map_mul,
      hafCambia f w Q Q' _ _ rfl (fun p _ q _ => h p q),productoLista,mul_assoc]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add,map_add]

/-- Integración por partes sobre cualquier conjunto que contenga las variables. -/
theorem pasoEn (hp : LeyPaso) {Q : α → α → R} (hs : ∀ a b, Q a b = Q b a) (p : α)
    (F : MvPolynomial α R) (T : Finset α) (hT : F.vars ⊆ T) :
    gaussL Q (X p * F) = ∑ q ∈ T, Q p q * gaussL Q (pderiv q F) := by
  refine (hp α R Q hs p F).trans (sum_subset hT fun q _ hq => ?_)
  change Q p q * gaussL Q (pderiv q F) = 0
  rw [pderiv_eq_zero_of_not_mem_vars hq,map_zero,mul_zero]

/-- Con la recurrencia, el funcional queda fijado por su valor en 1. -/
theorem unicidad (K : α → α → R) (Φ Ψ : MvPolynomial α R →ₗ[R] R)
    (h : ∀ p F, Φ (X p * F) = ∑ q ∈ F.vars, K p q * Φ (pderiv q F))
    (k : ∀ p F, Ψ (X p * F) = ∑ q ∈ F.vars, K p q * Ψ (pderiv q F)) (F : MvPolynomial α R) :
    Φ F * Ψ 1 = Φ 1 * Ψ F := by
  have aux : ∀ n (m : α →₀ ℕ), m.degree = n → Φ (monomial m 1) * Ψ 1 = Φ 1 * Ψ (monomial m 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm
      by_cases h0 : m = 0
      · subst h0
        rw [show (monomial (0 : α →₀ ℕ) (1:R)) = 1 from rfl]
      obtain ⟨p,hpm⟩ := Finsupp.support_nonempty_iff.mpr h0
      have hle : Finsupp.single p 1 ≤ m := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpm)
      set d := m - Finsupp.single p 1 with hd
      have hdm : Finsupp.single p 1 + d = m := add_tsub_cancel_of_le hle
      have hg : d.degree + 1 = n := by
        rw [← hm,← hdm,Finsupp.degree_add,Finsupp.degree_single,add_comm]
      have hX : (monomial m (1:R)) = X p * monomial d 1 := by
        rw [X,monomial_mul,hdm,one_mul]
      have e (Λ : MvPolynomial α R →ₗ[R] R) (q : α) :
          Λ (pderiv q (monomial d (1:R))) = (d q : R) * Λ (monomial (d - Finsupp.single q 1) 1) := by
        rw [pderiv_monomial,one_mul,← smul_eq_mul,← map_smul,smul_monomial,smul_eq_mul,mul_one]
      rw [hX,h,k,sum_mul,mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hq' : q ∈ d.support := by
        rcases (mem_vars q).mp hq with ⟨c,hc,hqc⟩
        have := Finsupp.support_single_subset hc
        rwa [mem_singleton.mp this] at hqc
      have hlq : Finsupp.single q 1 ≤ d := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq')
      have hdq : (d - Finsupp.single q 1).degree + 1 = d.degree := by
        conv_rhs => rw [← add_tsub_cancel_of_le hlq,Finsupp.degree_add,Finsupp.degree_single]
        rw [add_comm]
      have := ih _ (by omega) (d - Finsupp.single q 1) rfl
      rw [e,e]
      linear_combination (K p q * (d q : R)) * this
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : (monomial m c : MvPolynomial α R) = c • monomial m 1 := by
      rw [smul_monomial,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination c * aux _ m rfl
  | add F G hF hG => rw [map_add,map_add]; linear_combination hF + hG

end
end FilasR6.Gau
