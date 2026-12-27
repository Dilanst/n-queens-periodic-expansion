import ReinasTramo.Producto
import RangoDelRevelado

/-!
# Masa inclinada disponible en una terminación

El conjunto S de vacancias recibe la inclinación (k/M)^3. Las celdas de
la terminación R se pagan con su masa total. El resto requiere que cuatro
átomos de la misma terminación permanezcan en el subconjunto no revelado.
-/

namespace ReinasTramo
open Finset
noncomputable section
set_option maxHeartbeats 1600000

/-- El artículo 2 ya controla el caso no degenerado. Si M < 4, no
hay cuatro posiciones y el cociente totalizado vale cero. -/
theorem cuatroDisponibles {k M : ℕ} (hk : k ≤ M) :
    (k.descFactorial 4:ℝ) / M.descFactorial 4 ≤ ((k:ℝ)/M)^4 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by norm_num [Nat.factorial] : ((4:ℕ).factorial:ℝ) ≠ 0)]
  by_cases h : 4 ≤ M
  · exact ArticuloA.Revelado.cota_hipergeometrica k M 4 hk h (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : M < 4),Nat.cast_zero,div_zero]
    positivity

theorem disponible {α : Type} (E : Finset α) (p P : α → ℝ) (S R : α → Prop)
    [DecidablePred S] [DecidablePred R] {k M : ℕ} {C : ℝ} (hM : 0 < M)
    (hp : ∀ e ∈ E, 0 ≤ p e) (hm : ∑ e ∈ E, p e = (M:ℝ))
    (hc : ∑ e ∈ E, (if R e then p e else 0) ≤ C)
    (h₁ : ∀ e ∈ E, S e ∨ R e → P e ≤ (k:ℝ)/M)
    (h₄ : ∀ e ∈ E, ¬ S e → ¬ R e → P e ≤ ((k:ℝ)/M)^4) :
    (∑ e ∈ E, p e * P e * (if S e then ((k:ℝ)/M)^3 else 1)) ≤
      (k:ℝ)*(((k:ℝ)/M)^3+C/M) := by
  let x := (k:ℝ)/M
  have hx : 0 ≤ x := by unfold x; positivity
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hM
  have per (e : α) (he : e ∈ E) :
      p e * P e * (if S e then x^3 else 1) ≤
        p e * x^4 + (if R e then p e else 0)*x := by
    have hpe := hp e he
    by_cases hs : S e
    · rw [if_pos hs]
      have ha : 0 ≤ (if R e then p e else 0)*x := by split <;> positivity
      refine le_add_of_le_of_nonneg ?_ ha
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h₁ e he (Or.inl hs)) hpe) (pow_nonneg hx 3)).trans_eq ?_
      change p e*x*x^3 = p e*x^4
      ring
    · rw [if_neg hs,mul_one]
      by_cases hr : R e
      · rw [if_pos hr]
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (h₁ e he (Or.inr hr)) hpe)
      · rw [if_neg hr,zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (h₄ e he hs hr) hpe
  refine (sum_le_sum per).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,hm]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hx)).trans_eq ?_
  unfold x
  field_simp
  <;> ring

end
end ReinasTramo
