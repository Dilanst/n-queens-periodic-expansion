import ReinasExtraccion.Cubiertas
import ReinasExtraccion.Fibras
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {U : Atomos} {L : Finset ℕ} {s h : ℕ} {w : Finset ℕ → ℂ → ℂ}

/-- Se inspeccionan las entradas de la hoja de fondo, incluidas las
    vacantes. La normalización de cada par es 1/s, no 1/(s-h). -/
def Plana (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ) (s h : ℕ) :=
  ∃ (v : Finset ℕ → ℝ) (H : PlanoTorres (s-h) U L v),
    (∀ e ∈ fibrasFila U L, w e 0 = (v e:ℂ)) ∧
    (∀ i j, H.entrada i j = (s:ℝ)⁻¹) ∧ (∀ a ∈ H.V, v {a} = 1)

theorem particionPlana (hpl : Plana U L w s h) :
    Zfila U L (fun e => w e 0) = ((fondo s h / Real.exp s : ℝ) : ℂ) := by
  obtain ⟨v,H,hv,hd,ha⟩ := hpl
  let D : Fin (s-h) → Fin (s-h) → ℝ := fun _ _ => (s:ℝ)⁻¹
  have hh := H.enlaza D (fun _ => 1) (fun _ => 1) 0
    (by intro i j; simp [hd,D])
    (by rw [prod_eq_one ha]; simp)
  have he : (∑ X ∈ familiaFila U L, ∏ e ∈ X, v e) = Real.exp 0 * perHoja D := by
    have hx := masaDeFibras hh
    unfold masaActiva Zfila at hx
    simp only [← Complex.ofReal_prod,← Complex.ofReal_sum,Complex.ofReal_re] at hx
    exact hx
  have hf : perHoja D = fondo s h / Real.exp s := by
    unfold fondo perHoja D
    rw [Finset.sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_const,card_univ,Fintype.card_fin,inv_pow,div_right_comm,
      div_self (Real.exp_pos _).ne',one_div]
  rw [← hf,← one_mul (perHoja D),← Real.exp_zero,← he,Complex.ofReal_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [Complex.ofReal_prod]
  exact prod_congr rfl (fun e he => hv e ((enFamilia.mp hx).1 he))

theorem cocientePlano {L' : Finset ℕ} (h₀ : Plana U L w s 0) (h₁ : Plana U L' w s h) :
    Zfila U L' (fun e => w e 0) / particionMascara U w L 0 =
      ((fondo s h / fondo s 0 : ℝ) : ℂ) := by
  rw [particionMascara,particionPlana h₁,particionPlana h₀,← Complex.ofReal_div,
    div_div_div_cancel_right₀ (Real.exp_pos _).ne']


end
end ReinasExtraccion
