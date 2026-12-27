import ReinasMomentos.DiscoEscalar
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}


theorem parProyC {y : Indice n → ℝ} {L U : ℝ}
    (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hy : ∀ i, Real.exp (y i) ∈ Set.Icc L U)
    {z w : Indice n → ℂ} {d : ℝ} (hd : 0 ≤ d) (hz : ∀ i, ‖z i-w i‖ ≤ d)
    (i : Indice n) :
    ‖-proyC y z i - -proyC y w i‖ ≤ amplificaC L U * d ∧
    ‖(z i - proyC y z i) - (w i - proyC y w i)‖ ≤ amplificaC L U * d := by
  have hr := diferenciaResolvente (b:=fun j => (z j).re) (c:=fun j => (w j).re)
    hn hl hu hd hy (fun j => (Complex.abs_re_le_norm (z j - w j)).trans (hz j)) i
  have hi := diferenciaResolvente (b:=fun j => (z j).im) (c:=fun j => (w j).im)
    hn hl hu hd hy (fun j => (Complex.abs_im_le_norm (z j - w j)).trans (hz j)) i
  have h := (Complex.norm_le_abs_re_add_abs_im (proyC y z i - proyC y w i)).trans
    (add_le_add hr hi)
  unfold amplificaC
  constructor
  · rw [show -proyC y z i - -proyC y w i = -(proyC y z i - proyC y w i) by ring,norm_neg]
    linarith only [h,hd]
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith only [hz i,h])

theorem proyNula (y : Indice n → ℝ) (hn : 0 < n) (i : Indice n) :
    proyC y 0 i = 0 := by
  have h := restaResolvente hn y 0 0
  rw [sub_self,sub_self] at h
  change Complex.mk (resolvente y 0 i) (resolvente y 0 i) = 0
  rw [← h]
  rfl

theorem bolaProyC {y : Indice n → ℝ} {L U : ℝ}
    (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hy : ∀ i, Real.exp (y i) ∈ Set.Icc L U)
    {z : Indice n → ℂ} {d : ℝ} (hd : 0 ≤ d) (hz : bolaC d z)
    (i : Indice n) :
    ‖-proyC y z i‖ ≤ amplificaC L U * d ∧
    ‖z i - proyC y z i‖ ≤ amplificaC L U * d := by
  have h := parProyC (z:=z) (w:=0) hn hl hu hy hd
    (fun j => by simpa only [Pi.zero_apply, sub_zero] using hz j) i
  simpa only [proyNula _ hn,neg_zero,Pi.zero_apply,sub_zero] using h


theorem factorAcotadoC (i : Indice n) : ‖(factorCelda i : ℂ)‖ ≤ 1 := by
  cases i <;> simp [factorCelda]

theorem bolaCerrada : LeyBolaC := by
  intro L U hl hu
  let A := amplificaC L U
  let R := radioC L U
  let k := A*R
  have hA : 1 ≤ A := by
    unfold A amplificaC
    exact le_add_of_nonneg_right (by unfold tasa;positivity)
  have hAp : 0 < A := by linarith only [hA]
  have hR : 0 < R := by
    change 0 < 1 / (100 * A) / A
    positivity
  have hRk : R ≤ k := le_mul_of_one_le_left hR.le hA
  have hk : k*A = 1/100 := by
    change A * (1 / (100 * A) / A) * A = 1/100
    field_simp <;> ring
  have hk' : 2*k ≤ 1 := by
    have h := le_mul_of_one_le_right (hR.le.trans hRk) hA
    linarith only [h,hk]
  refine ⟨hR, div_pos hR (by positivity),?_⟩
  intro n y t hn hy ht
  have ha (i : Indice n) : ‖t * (factorCelda i : ℂ) * (Real.exp (y i) : ℂ)‖ ≤ R / 100 := by
    rw [norm_mul,norm_mul,Complex.norm_real (Real.exp (y i)),Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have h₀ : ‖t‖ * ‖(factorCelda i : ℂ)‖ ≤ ‖t‖ := mul_le_of_le_one_right (norm_nonneg _) (factorAcotadoC i)
    refine (mul_le_mul (h₀.trans ht) (hy i).2 (Real.exp_pos _).le ((norm_nonneg _).trans ht)).trans ?_
    change R / (100 * U) * U ≤ R / 100
    exact le_of_eq (by field_simp <;> ring)
  have he (z w : Indice n → ℂ) (hz : bolaC R z) (hw : bolaC R w)
      (d : ℝ) (hd : 0 ≤ d) (hzw : ∀ i, ‖z i-w i‖ ≤ d) (i : Indice n) :
      ‖pasoC y t z i - pasoC y t w i‖ ≤ d / 2 := by
    obtain ⟨h₁,h₂⟩ := bolaProyC hn hl hu hy hR.le hz i
    obtain ⟨h₃,h₄⟩ := bolaProyC hn hl hu hy hR.le hw i
    obtain ⟨h₅,h₆⟩ := parProyC hn hl hu hy hd hzw i
    refine (parteLocalC hk' ((ha i).trans (by linarith only [hR,hRk])) h₁ h₃ h₂ h₄ h₅ h₆).trans ?_
    change 30 * k * (A*d) ≤ d/2
    rw [show 30 * k * (A*d) = 30*(k*A)*d by ring,hk]
    linarith only [hd]
  refine ⟨?_,he⟩
  intro z hz i
  have h₀ : bolaC R (0 : Indice n → ℂ) := fun j => by simp [hR.le]
  have h₁ := he z 0 hz h₀ R hR.le (fun j => by simpa only [Pi.zero_apply,sub_zero] using hz j) i
  have h₂ : ‖pasoC y t 0 i‖ ≤ R/2 := by
    let a := t * (factorCelda i : ℂ) * (Real.exp (y i) : ℂ)
    have h : ‖1-a‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one]
      have h₃ : ‖a‖ ≤ R/100 := ha i
      linarith only [h₃,hk',hRk])
    have hb := cuboPotencia (by simp : ‖(1:ℂ)‖ ≤ 2) h
    rw [sub_sub_cancel] at hb
    have h' : ‖1-(1-a)^3‖ ≤ R/2 := by
      rw [one_pow] at hb
      have h₃ : ‖a‖ ≤ R/100 := ha i
      linarith only [hR,hb,h₃]
    simpa [pasoC,proyNula y hn,colaC,cuboC,a] using h'
  rw [← sub_add_cancel (pasoC y t z i) (pasoC y t 0 i)]
  exact (norm_add_le _ _).trans (by change _ ≤ R; linarith only [h₁,h₂])

end
end ReinasMomentos
