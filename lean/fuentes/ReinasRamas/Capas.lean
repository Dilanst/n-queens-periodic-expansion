import ReinasFibras

/-! B6. Se extrae cada soporte antes de tomar normas. El recorte no emplea
la permanente de la máscara ni un logaritmo holomorfo de esa permanente. -/
namespace ReinasRamas.Capas
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes
open ReinasFibras.Hoja ReinasFirmada.Fases
open ReinasDiscos.Ancla (Clase)
open ReinasDoble.Borde (coste)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s n : ℕ} {R B lam : ℝ} {D : Fin s → Fin s → ℝ}

def pieza (D : Fin s → Fin s → ℝ) (U : Finset (Fin s × Fin s)) : ℝ :=
  ((s:ℝ)^U.card * ∏ e ∈ U, centrada D e) * (s-U.card).factorial / s.factorial

def capa (D : Fin s → Fin s → ℝ) (j : ℕ) : ℝ :=
  ∑ U ∈ parciales s, if U.card = j then pieza D U else 0

def corta (D : Fin s → Fin s → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ range l, capa D j

theorem lectura (D : Fin s → Fin s → ℝ) (j : ℕ) :
    jet (polDisco D) j = (capa D j:ℂ) := by
  change jet (fun z => ∑ U ∈ parciales s, (pieza D U:ℂ) * z^U.card) j = _
  rw [ReinasExtraccion.jetFinito (parciales s)
    (fun U z => (pieza D U:ℂ) * z^U.card) (fun _ _ => by fun_prop),capa,Complex.ofReal_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [jetEscala _ (f:=fun z => z^U.card) (by fun_prop),jetMonomio]
  split <;> simp

theorem lecturaTotal (hs : 0 < s) (D : Fin s → Fin s → ℝ) {l : ℕ} (hl : s < l) :
    corta D l = Hhoja D := by
  rw [corta,expansionHoja hs]
  unfold capa
  rw [sum_comm]
  refine sum_congr rfl fun U h => ?_
  have hc : U.card ∈ range l := mem_range.mpr ((cabeParcial h).trans_lt hl)
  simp [hc,pieza]

theorem cotaCapa (hR : 0 < R) (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖polDisco D z‖ ≤ B)
    (j : ℕ) : |capa D j| ≤ B*R⁻¹^j := by
  have hd : DifferentiableOn ℂ (polDisco D) (closedBall 0 R) := by
    unfold polDisco
    fun_prop
  have h := cauchyDeJet hR hd (fun z hz => hb z (by simpa only
    [mem_closedBall,dist_zero_right,hz] using le_refl R)) j
  rwa [lectura,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv,← inv_pow] at h

theorem colaFinita (hs : 0 < s) (hR : 1 < R) (hB : 0 ≤ B)
    (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖polDisco D z‖ ≤ B) (l : ℕ) :
    |Hhoja D - corta D l| ≤ B*R⁻¹^l/(1-R⁻¹) := by
  have h0 := zero_lt_one.trans hR
  have hi : 0 < 1-R⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR)
  rw [← lecturaTotal hs D (l:=l+(s+1)) (by omega),corta,corta,sum_range_add,
    add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (s+1), B*R⁻¹^l * R⁻¹^j := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_assoc,← pow_add]
      exact cotaCapa h0 hb _
    _ ≤ _ := by
      rw [← mul_sum,le_div_iff₀ hi,mul_assoc,geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem radio (a : Escala lam) : 1 < a.R := by
  have h₀ : 0 < a.R := by linarith only [a.hr,a.hR]
  have hh : a.r < a.R := by linarith only [a.hr,a.hR]
  have h := mul_pos a.hl (sub_pos.mpr (Real.log_lt_log a.hr hh))
  rw [← a.enlace] at h
  by_contra! hh'
  exact (not_le_of_gt h) (Real.log_nonpos h₀.le hh')

theorem disco (a : Escala lam) :
    ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D a.C a.ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      prefijo D a.C a.ρ a.Y a.X ≤ a.T →
      ∀ z ∈ closedBall (0:ℂ) a.R, ‖polDisco D z‖ ≤ exterior a+1 := by
  have hr := zero_lt_one.trans (radio a)
  have hg := (mul_le_mul_of_nonneg_right (a.hx.trans a.hy).le a.hρ).trans_lt a.hg
  have hm : 0 ≤ exterior a := Real.sqrt_nonneg _
  have he := (hr.trans a.he).le
  filter_upwards [eventually_gt_atTop 0,mayoranteDeCrecimiento (coste a.C a.ρ a.E)
    hr a.he hm (W:=0) (B:=exterior a+1) (by simp)] with s hs hc
  intro D hd hf hj ht z hz
  have hp := hc D (fun _ => (logUnif s : ℂ)) (by simp)
    (desdeCuadratica he a.hx hm (cuadraticaPrefijo a hd hf hj ht))
    (crecimiento hd he hg hf hj)
  have hu := cotaDisco hs hp z hz
  rwa [discoNormalizado hs,Complex.ofReal_exp,mul_comm (Complex.exp _),mul_assoc,
    ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one] at hu

def largo (d J n : ℕ) := d*(ordenInsercion J n + 1)

theorem reduceCola {d : ℕ} (hd : 2 ≤ R^d) (hR : 1 < R) (hB : 0 ≤ B)
    (hn : 0 < n) (J : ℕ) :
    B*R⁻¹^(largo d J n)/(1-R⁻¹) ≤ (B/(1-R⁻¹))/(n:ℝ)^(J+2) := by
  have h0 := zero_lt_one.trans hR
  have hi := sub_pos.mpr (inv_lt_one_of_one_lt₀ hR)
  have hg : R⁻¹^d ≤ 1/2 := by
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd
  rw [largo,pow_mul,show ∀ x : ℝ, B*x/(1-R⁻¹) = (B/(1-R⁻¹))*x from fun x => by ring,
    show ∀ x : ℝ, B/(1-R⁻¹)/x = (B/(1-R⁻¹))*(1/x) from fun x => by ring]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hg _).trans
    (colaOrdenInsercion J hn)) (div_nonneg hB hi.le)

theorem ordenLog (a : Escala lam) :
    ∃ d : ℕ, ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D a.C a.ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      prefijo D a.C a.ρ a.Y a.X ≤ a.T → ∀ n : ℕ, 0 < n → ∀ J : ℕ,
      |Hhoja D - corta D (largo d J n)| ≤
        ((exterior a+1)/(1-a.R⁻¹))/(n:ℝ)^(J+2) := by
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (radio a)).eventually_ge_atTop 2).exists
  refine ⟨d,?_⟩
  have hB : 0 ≤ exterior a+1 := add_nonneg (Real.sqrt_nonneg _) zero_le_one
  filter_upwards [eventually_gt_atTop 0,disco a] with s hs hs'
  intro D h f j p n hn J
  exact (colaFinita hs (radio a) hB (hs' D h f j p) _).trans
    (reduceCola hd (radio a) hB hn J)

end
end ReinasRamas.Capas

