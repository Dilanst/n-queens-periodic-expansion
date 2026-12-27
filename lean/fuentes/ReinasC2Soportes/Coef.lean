import ReinasC2Cambio

/-! La misma carta del menor en todos los soportes de una máscara.
Las identidades conservan el signo de la diferencia de la legalidad. -/
namespace ReinasC2Soportes.Coef
open Finset ReinasInserta ReinasExtraccion ReinasC2Paso ReinasC2Avance
open ReinasEmpareja ReinasCierreDos
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

variable {s : ℕ} {A : Finset (Sitio s)} {C σ a γ : ℝ}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
  {D : Sitio s → Sitio s → Prop} {f : ReinasC2Paso.Campo.Escalar s}

def pieza (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (U : Finset (Sitio s)) : ℝ :=
  if ejesLibres U then
    diferenciaActiva (Oblicuas.legal D) U * (∏ e ∈ U, M e.1 e.2) * Real.exp (f U)
  else 0

theorem vacia (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop) (hv : f ∅ = 0) :
    pieza M D f ∅ = 1 := by
  have hh : ejesLibres (∅ : Finset (Sitio s)) := by simp [ejesLibres]
  simp [pieza,hh,diferenciaActiva,Oblicuas.vacio,hv]

theorem relativo (hg : Cortos.Gamma A M a γ f)
    (U : Finset (Sitio s)) (hu : U ⊆ A) (hs : (U.card : ℝ) ≤ a*s) :
    ∃ δ : ℝ, |δ| ≤ Real.exp (-γ*s) ∧
      diferenciaActiva (activaMenor M (Oblicuas.legal D)) U = pieza M D f U * (1+δ) := by
  by_cases h : ejesLibres U
  · obtain ⟨δ,hd,hδ⟩ := (hg U hu h hs).2
    refine ⟨δ,hδ,?_⟩
    rw [UnionFisica.factor,dif_pos h] at hd
    rw [diferenciaMenor,inclusionMenor M h,hd,pieza,if_pos h]
    ring
  · refine ⟨0,by rw [abs_zero]; exact (Real.exp_pos _).le,?_⟩
    rw [diferenciaMenor,pIncluye,imposiblePerm M h,zero_div,mul_zero,pieza,if_neg h,zero_mul]

theorem cotaPieza (hM : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0)
    (U : Finset (Sitio s)) (hu : U ⊆ A) (hs : (U.card : ℝ) ≤ a*s) :
    |pieza M D f U| ≤ (2*Real.exp 1*C/s)^U.card := by
  by_cases h₀ : U = ∅
  · subst U
    rw [vacia M D hv,abs_one,card_empty,pow_zero]
  have hm := ReinasFisica.Fisico.deClase hM hσ
  have hC : 0 ≤ C := zero_le_one.trans hm.capacidad
  by_cases h : ejesLibres U
  · have hw : |∏ e ∈ U, M e.1 e.2| ≤ (C/s)^U.card := by
      have hn : 0 ≤ ∏ e ∈ U, M e.1 e.2 := prod_nonneg fun e _ => (hm.entrada e.1 e.2).1
      rw [abs_of_nonneg hn]
      calc
        (∏ e ∈ U, M e.1 e.2) ≤ ∏ _e ∈ U, C/(s:ℝ) :=
          prod_le_prod (fun e _ => (hm.entrada e.1 e.2).1) (fun e _ => (hm.entrada e.1 e.2).2)
        _ = _ := by rw [prod_const]
    have he : |Real.exp (f U)| ≤ (Real.exp 1)^U.card := by
      rw [abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul,mul_one]
      exact Real.exp_le_exp.mpr (hg U hu h hs).1
    rw [pieza,if_pos h,abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (Oblicuas.cota D U) hw (abs_nonneg _) (by positivity))
      he (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow,← mul_pow]
    exact congrArg (fun x : ℝ => x^U.card) (show 2*(C/s)*Real.exp 1 = 2*Real.exp 1*C/s by ring)
  rw [pieza,if_neg h,abs_zero]
  positivity

theorem cotas (hM : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0) :
    ∀ U ⊆ A, (U.card : ℝ) ≤ a*s →
      |pieza M D f U| ≤ (2*Real.exp 1*C/s)^U.card ∧
      |diferenciaActiva (activaMenor M (Oblicuas.legal D)) U - pieza M D f U| ≤
        (2*Real.exp 1*C/s)^U.card * Real.exp (-γ*s) := by
  intro U hu hs
  have hc := cotaPieza (D:=D) hM hσ hg hv U hu hs
  obtain ⟨δ,hδ,he⟩ := relativo (D:=D) hg U hu hs
  refine ⟨hc,?_⟩
  rw [he,show pieza M D f U * (1+δ) - pieza M D f U = pieza M D f U * δ by ring,abs_mul]
  exact mul_le_mul hc hδ (abs_nonneg _) ((abs_nonneg _).trans hc)

end
end ReinasC2Soportes.Coef
