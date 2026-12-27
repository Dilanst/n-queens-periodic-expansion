import ReinasNexos.Factores

namespace ReinasNexos.Cola
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800

open Factores

variable {κ : Type} {S U A : Finset κ} {Γ : Finset (Finset κ)}
    {D : κ → κ → Prop} {v f : Finset κ → ℝ}

def cargo (v : Finset κ → ℝ) (U : Finset κ) : ℝ :=
  (2*Real.exp 1)^U.card * |v U|

theorem noNeg (v : Finset κ → ℝ) (U : Finset κ) :
    0 ≤ cargo v U := by unfold cargo; positivity

theorem mayor (D : κ → κ → Prop) (v : Finset κ → ℝ) (T : Finset (Finset κ)) :
    (2*Real.exp 1)^(unionDe T).card * |prodPeso D v T| ≤ ∏ j ∈ T, cargo v j := by
  have he : (unionDe T).card ≤ ∑ j ∈ T, j.card :=
    card_biUnion_le (s:=T) (t:=id)
  have hc : (1:ℝ) ≤ 2*Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hl : |prodPeso D v T| ≤ ∏ j ∈ T, |v j| := by
    unfold prodPeso legal
    split
    · rw [one_mul,Finset.abs_prod]
    · rw [zero_mul,abs_zero]; exact prod_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul (pow_le_pow_right₀ hc he) hl (abs_nonneg _) (by positivity)).trans ?_
  simp only [cargo,prod_mul_distrib,prod_pow_eq_pow_sum,le_refl]

theorem masa (D : κ → κ → Prop) (v : Finset κ → ℝ) (Γ : Finset (Finset κ))
    (A : Finset κ) :
    (∑ U ∈ A.powerset, (2*Real.exp 1)^U.card * |diferenciaActiva (valor D v Γ) U|) ≤
      Real.exp (∑ T ∈ Γ, cargo v T) := by
  calc
    _ ≤ ∑ U ∈ A.powerset, ∑ T ∈ Γ.powerset,
        if unionDe T = U then ∏ j ∈ T, cargo v j else 0 := by
      refine sum_le_sum fun U _ => ?_
      rw [coef]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun T _ => ?_
      by_cases he : unionDe T = U
      · subst U
        simpa only [if_pos rfl] using mayor D v T
      simp [he]
    _ ≤ ∑ T ∈ Γ.powerset, ∏ j ∈ T, cargo v j := by
      rw [sum_comm]
      refine sum_le_sum fun T _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact prod_nonneg fun _ _ => noNeg _ _
    _ ≤ _ := by
      rw [← prod_one_add,Real.exp_sum]
      refine prod_le_prod (fun i _ => add_nonneg zero_le_one (noNeg v i)) ?_
      intro i _
      rw [add_comm]
      exact Real.add_one_le_exp _

theorem resto (D : κ → κ → Prop) (v : Finset κ → ℝ) (Γ : Finset (Finset κ))
    (A : Finset κ) (ζ : ℝ) (s : ℕ) :
    let F := valor D v Γ
    normaSitios A (fun S => F S - Larga.prefijo ζ s F S) ≤
      Real.exp (-(ζ*s)) * Real.exp (∑ T ∈ Γ, cargo v T) := by
  intro F
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (masa D v Γ A) (by positivity))
  unfold normaSitios
  rw [mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [Larga.extrae]
  split
  · rename_i h
    have hb := Real.exp_le_exp.mpr (show (0:ℝ) ≤ -(ζ*s)+U.card by linarith)
    rw [Real.exp_zero,Real.exp_add] at hb
    rw [mul_pow,← Real.exp_nat_mul, mul_one]
    change (2:ℝ)^U.card * |diferenciaActiva F U| ≤ _
    exact (le_mul_of_one_le_right (by positivity) hb).trans_eq (by unfold F;ring)
  · rw [abs_zero,mul_zero]
    positivity

theorem aproxima {f g : Finset κ → ℝ} {b ε : ℝ}
    (hp : ∀ S ⊆ A, 0 < g S) (hl : normaSitios A (fun S => Real.log (g S)) ≤ b)
    (he : normaSitios A (fun S => f S - g S) ≤ ε)
    (hc : ε * Real.exp b ≤ 1/2) :
    (∀ S ⊆ A, 0 < f S) ∧ normaSitios A (fun S => Real.log (f S)) ≤ b + 2*(ε*Real.exp b) := by
  let R := fun S => (f S - g S) * Real.exp (-Real.log (g S))
  have hr : normaSitios A R ≤ ε * Real.exp b := by
    have hm : normaSitios A (fun S => -Real.log (g S)) ≤ b :=
      (Gas.signo A (fun S => Real.log (g S))).trans_le hl
    exact (normaSitios_producto _ _ _).trans (mul_le_mul he (normaSitios_exp hm)
      (normaSitios_nn _ _) ((normaSitios_nn _ _).trans he))
  have hr' (S) (h : S ⊆ A) : 0 < 1+R S := by
    have hh := abs_le.mp ((evaluaSitios R h).trans (hr.trans hc))
    linarith
  have hx (S) (h : S ⊆ A) : f S = g S * (1+R S) := by
    unfold R
    rw [Real.exp_neg,Real.exp_log (hp S h)]
    have hn := (hp S h).ne'
    field_simp
  refine ⟨fun S h => (hx S h).symm ▸ mul_pos (hp S h) (hr' S h),?_⟩
  refine (normaSitios_congr (g:=fun S => Real.log (g S) + Real.log (1+R S)) ?_).trans_le
    ((normaSitios_suma _ _ _).trans (add_le_add hl (normaSitios_log hr hc)))
  intro S h
  exact (congrArg Real.log (hx S h)).trans (Real.log_mul (hp S h).ne' (hr' S h).ne')

/-- Se requiere la identidad de la representación sólo en caras
estrictamente más pequeñas que el corte. -/
theorem transfiere {ζ : ℝ} {s : ℕ} (hn : 8 ≤ ζ*s)
    (hc : (∑ T ∈ Γ, cargo v T) ≤ ζ*s/16)
    (he : ∀ S ⊆ A, (S.card:ℝ) < ζ*s → valor D v Γ S = f S)
    (hp : ∀ S ⊆ A, 0 < valor D v Γ S)
    (hl : normaSitios A (fun S => Real.log (valor D v Γ S)) ≤ ζ*s/8) :
    (∀ S ⊆ A, 0 < Larga.prefijo ζ s f S) ∧
    normaSitios A (fun S => Real.log (Larga.prefijo ζ s f S)) ≤ ζ*s/4 := by
  let g := valor D v Γ
  have hpre (S) (h : S ⊆ A) : Larga.prefijo ζ s f S = Larga.prefijo ζ s g S := by
    refine sum_congr rfl fun T ht => ?_
    split
    · rfl
    rename_i hn'
    refine sum_congr rfl fun U hu => ?_
    have hU := mem_powerset.mp hu
    have ht' := mem_powerset.mp ht
    rw [show g U = f U from he U (hU.trans (ht'.trans h))
      (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hU)) (lt_of_not_ge hn'))]
  have hm : normaSitios A (fun S => Larga.prefijo ζ s f S - g S) ≤
      Real.exp (-(ζ*s)) * Real.exp (∑ T ∈ Γ, cargo v T) := by
    refine (normaSitios_congr (g:=fun S => -(g S - Larga.prefijo ζ s g S)) ?_).trans_le
      ((Gas.signo A (fun S => g S - Larga.prefijo ζ s g S)).trans_le (resto D v Γ A ζ s))
    intro S h
    rw [hpre S h]
    exact (neg_sub _ _).symm
  have hb : Real.exp (-(ζ*s)) * Real.exp (∑ T ∈ Γ, cargo v T) * Real.exp (ζ*s/8) ≤ 1/2 := by
    rw [← Real.exp_add,← Real.exp_add]
    refine (Real.exp_le_exp.mpr (show -(ζ*s) + (∑ T ∈ Γ, cargo v T) + ζ*s/8 ≤ -1 by linarith)).trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  obtain ⟨h1,h2⟩ := aproxima hp hl hm hb
  exact ⟨h1,h2.trans (by linarith)⟩

end
end ReinasNexos.Cola
