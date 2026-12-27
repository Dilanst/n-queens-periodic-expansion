import ReinasC2Radios.Traslado
import Mathlib.Analysis.Complex.TaylorSeries

/-! Taylor en una recta compleja y expansión en las coordenadas de los sitios. -/
namespace ReinasC2Cambio.Recta
open ReinasC2Radios.Traslado ReinasC2Campo.Potencial
open ReinasEmpareja.Local (Sitio)
open ReinasFisica.Coordenadas (E borra)
open Finset Metric
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 3200

variable {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {ζ χ δ R : ℝ} {f : E s → ℂ}

/-- La regla de composición se aplica sólo en la bola de analiticidad y su preimagen. -/
theorem diagonal (ha : AnalyticOnNhd ℂ f (ball 0 R)) (hR : 0 < R)
    (g : ℂ →L[ℂ] E s) (r : ℕ) :
    iteratedDeriv r (f ∘ g) 0 = iteratedFDeriv ℂ r f 0 (fun _ => g 1) := by
  have h₀ : g 0 ∈ ball 0 R := by rw [map_zero]; exact mem_ball_self hR
  have hu : UniqueDiffOn ℂ (ball (0 : E s) R) := isOpen_ball.uniqueDiffOn
  have hv : UniqueDiffOn ℂ (g ⁻¹' ball 0 R) :=
    (isOpen_ball.preimage g.continuous).uniqueDiffOn
  have hc : ContDiffOn ℂ r f (ball 0 R) := ha.contDiffOn hu
  have hd : ContDiffAt ℂ r (f ∘ g) 0 :=
    ((ha _ h₀).comp (g.analyticAt 0)).contDiffAt
  have he := g.iteratedFDerivWithin_comp_right hc hu hv h₀ (i:=r) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hv hd h₀,
    iteratedFDerivWithin_eq_iteratedFDeriv hu (ha _ h₀).contDiffAt h₀, map_zero] at he
  rw [iteratedDeriv_eq_iteratedFDeriv, he, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- Un disco de radio dos sirve también para la dirección nula. -/
theorem sumaDiagonal (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (v : E s) (hv : 2*‖v‖ < R) :
    HasSum (fun r : ℕ => (r.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ r f 0 (fun _ => v))
      (f v) := by
  let g := ContinuousLinearMap.toSpanSingleton ℂ v
  have hR : 0 < R := lt_of_le_of_lt (by positivity) hv
  have h₁ : g 1 = v := by simp only [g,ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  have hd : DifferentiableOn ℂ (f ∘ g) (ball 0 2) := by
    intro z hz
    have hin : g z ∈ ball 0 R := by
      rw [mem_ball_zero_iff,show g z = z • v from rfl,norm_smul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_lt hv
    exact ((ha _ hin).differentiableAt.comp z (g.differentiableAt)).differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball hd
    (show (1 : ℂ) ∈ ball 0 2 by rw [mem_ball_zero_iff,norm_one]; norm_num)
  simpa only [sub_zero,one_pow,one_smul,diagonal ha hR g,Function.comp_apply,h₁,smul_eq_mul,one_mul]
    using h

theorem descompone (x : Punto s) :
    complejo x = ∑ i, (x i : ℂ) • borra {i} := by
  apply (WithLp.equiv 1 (Sitio s → ℂ)).injective
  funext j
  change (x j : ℂ) = (PiLp.proj (𝕜:=ℂ) 1 (fun _ : Sitio s => ℂ) j)
    (∑ i, (x i : ℂ) • borra {i})
  simp only [map_sum,map_smul,borra,sum_singleton,smul_eq_mul]
  change (x j : ℂ) = ∑ i, (x i : ℂ) * (if j = i then 1 else 0)
  simp [mul_ite]

variable (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)

/-- Cada posición se expande por separado, sin excluir coincidencias. -/
theorem palabras (h₀ : (0 : E s) ∈ ball 0 (ζ*s)) (x : Punto s) (r : ℕ) :
    (∑ i : Fin r → Sitio s, analitica P r i * ∏ j, x (i j)) =
      ((r.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ r (baseCarta P) 0 (fun _ => complejo x)).re := by
  let D := iteratedFDeriv ℂ r (baseCarta P) 0
  have he : D (fun _ => complejo x) = ∑ i : Fin r → Sitio s,
      (∏ j, (x (i j) : ℂ)) * D (fun j => borra {i j}) := by
    refine (congrArg (fun v : E s => D (fun _ => v)) (descompone x)).trans ?_
    refine (D.map_sum (α:=fun _ : Fin r => Sitio s)
      (fun _ i => (x i : ℂ) • borra {i})).trans ?_
    refine sum_congr rfl fun i _ => ?_
    exact D.map_smul_univ (fun j => (x (i j) : ℂ)) (fun j => borra {i j})
  change _ = ((r.factorial : ℂ)⁻¹ * D (fun _ => complejo x)).re
  rw [he,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_natCast r.factorial, ← Complex.ofReal_inv,
    ← Complex.ofReal_prod univ (fun j => x (i j)),
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold analitica
  rw [jetIgual (baseAnalitica P) r i 0 h₀]
  dsimp only [D]
  ring

/-- Evaluación de todos los grados de la parte analítica en el origen. -/
theorem recta (hs : 0 < s) (hz : 0 < ζ) (x : Punto s)
    (hx : radio ζ/s*(∑ i, |x i|) < 1) :
    HasSum (fun r : ℕ => ∑ i : Fin r → Sitio s, analitica P r i * ∏ j, x (i j))
      (baseCarta P (complejo x)).re := by
  have h : (18/ζ)/s * (∑ i, |x i|) < 1 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 18/ζ ≤ radio ζ from le_max_right _ _) (by positivity)) (by positivity)).trans_lt hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < (s:ℝ)),
    div_mul_eq_mul_div,div_lt_iff₀ hz] at h
  have hv : 2*‖complejo x‖ < ζ*s := by
    rw [sumaCompleja]
    nlinarith only [h,show 0 < ζ*s by positivity]
  exact (Complex.hasSum_re (sumaDiagonal (baseAnalitica P) _ hv)).congr_fun
    (palabras P (mem_ball_self (by positivity)) x)

end
end ReinasC2Cambio.Recta
