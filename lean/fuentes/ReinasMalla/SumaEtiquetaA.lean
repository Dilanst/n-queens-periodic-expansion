import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Suma de una etiqueta, 1: integral con parámetro y primitiva con resto

`se_integral`: si F es C^r conjunta, p ↦ ∫ θ in 0..1, F (p, θ) también lo es. Sale de la convolución con
parámetro. `se_resto`: para G de clase C^(r+1) hay P de clase C^(r+1) y Q de clase C^r con
P(z + M h e) - P(z) = h G(z) + h² Q(z).
-/
namespace ReinasMalla
open MeasureTheory Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- La integral con parámetro conserva la clase C^r. -/
theorem se_integral {r : ℕ∞} {F : E × ℝ → ℝ} (hF : ContDiff ℝ r F) :
    ContDiff ℝ r fun p => ∫ θ in (0:ℝ)..1, F (p,θ) := by
  let χ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let g : E → ℝ → ℝ := fun p t => χ t * F (p,-t)
  let f : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun _ => 1
  have hg : ContDiff ℝ r (↿g) := by
    refine (χ.contDiff.comp contDiff_snd).mul (hF.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hf : LocallyIntegrable f volume :=
    ((integrableOn_const (C := (1:ℝ))).mpr (Or.inr (by simp))).integrable_indicator measurableSet_Ioc
      |>.locallyIntegrable
  have h := contDiffOn_convolution_right_with_param_comp (μ := volume) (n := r)
    (ContinuousLinearMap.lsmul ℝ ℝ) (s := (univ : Set E)) (v := fun _ => (0:ℝ)) contDiffOn_const (f := f)
    (g := g) (k := Metric.closedBall 0 3) isOpen_univ (isCompact_closedBall _ _)
    (fun p x _ hx => by
      have : χ x = 0 := χ.zero_of_le_dist (by
        have := Metric.mem_closedBall.not.mp hx
        exact (not_le.mp this).le)
      simp [g,this]) hf hg.contDiffOn
  rw [contDiffOn_univ] at h
  refine (funext fun p => ?_ : (fun p => ∫ θ in (0:ℝ)..1, F (p,θ)) = _) ▸ h
  rw [intervalIntegral.integral_of_le zero_le_one,convolution_def,← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · have : χ (0-t) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
      constructor
      · show -(2:ℝ) ≤ _; linarith [ht.2]
      · show _ ≤ (2:ℝ); linarith [ht.1])
    simp only [indicator_of_mem ht,f,g,this]
    simp
  · simp [indicator_of_not_mem ht,f]

/-- Taylor de orden dos con resto integral, en la forma que se usa. -/
theorem se_taylor {φ ψ ψ' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt φ (ψ t) t) (h2 : ∀ t, HasDerivAt ψ (ψ' t) t)
    (h3 : Continuous ψ') : φ 1 - φ 0 = ψ 0 + ∫ t in (0:ℝ)..1, (1-t) * ψ' t := by
  have hd (t : ℝ) : HasDerivAt (fun t => (1-t)*ψ t + φ t) ((1-t)*ψ' t) t := by
    have := (((hasDerivAt_id t).const_sub 1).mul (h2 t)).add (h1 t)
    refine this.congr_deriv ?_
    simp only [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((continuous_const.sub continuous_id).mul h3).intervalIntegrable _ _)]
  ring

/-- Primitiva en la dirección e, con el resto de segundo orden. -/
theorem se_resto {r : ℕ} {G : E → ℝ} (hG : ContDiff ℝ ((r+1 : ℕ) : ℕ∞) G) (e : E) (l k : E →L[ℝ] ℝ)
    (hl : l e = 1) {M : ℝ} (hM : M ≠ 0) :
    ∃ P Q : E → ℝ, ContDiff ℝ ((r+1 : ℕ) : ℕ∞) P ∧ ContDiff ℝ (r : ℕ∞) Q ∧
      ∀ z, P (z + (M * k z) • e) - P z = k z * G z + (k z)^2 * Q z := by
  let D : E → ℝ := fun z => fderiv ℝ G z e
  have hD : ContDiff ℝ (r : ℕ∞) D := (hG.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hG1 : Differentiable ℝ G := hG.differentiable (by exact_mod_cast Nat.succ_pos r)
  refine ⟨fun z => l z / M * ∫ θ in (0:ℝ)..1, G (z + ((θ-1) * l z) • e),
    fun z => ∫ θ in (0:ℝ)..1, (1-θ) * (M * D (z + (θ * (M * k z)) • e)),?_,?_,fun z => ?_⟩
  · refine (l.contDiff.div_const M).mul (se_integral (F := fun p => G (p.1 + ((p.2-1) * l p.1) • e)) ?_)
    exact hG.comp (contDiff_fst.add (((contDiff_snd.sub contDiff_const).mul
      (l.contDiff.comp contDiff_fst)).smul contDiff_const))
  · refine se_integral (F := fun p => (1-p.2) * (M * D (p.1 + (p.2 * (M * k p.1)) • e))) ?_
    exact (contDiff_const.sub contDiff_snd).mul (contDiff_const.mul (hD.comp (contDiff_fst.add
      ((contDiff_snd.mul (contDiff_const.mul (k.contDiff.comp contDiff_fst))).smul contDiff_const))))
  set h := k z
  let y := l z
  let g : ℝ → ℝ := fun t => G (z + (t-y) • e)
  have hg (t : ℝ) : HasDerivAt g (D (z + (t-y) • e)) t := by
    have a : HasDerivAt (fun t : ℝ => z + (t-y) • e) ((1:ℝ) • e) t :=
      (((hasDerivAt_id t).sub_const y).smul_const e).const_add z
    have := (hG1 (z + (t-y) • e)).hasFDerivAt.comp_hasDerivAt t a
    simpa [D,g,Function.comp_def] using this
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let φ : ℝ → ℝ := fun t => 1/M * ∫ w in (0:ℝ)..(y + t*(M*h)), g w
  have hφ (s : ℝ) : l (z + s • e) / M * ∫ θ in (0:ℝ)..1, G (z + s • e + ((θ-1) * l (z + s • e)) • e) =
      1/M * ∫ w in (0:ℝ)..(y+s), g w := by
    have e1 : l (z + s • e) = y + s := by simp [hl,y]
    have e2 : (y+s) * ∫ θ in (0:ℝ)..1, g ((y+s)*θ) = ∫ w in (0:ℝ)..(y+s), g w := by
      rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left (f := g),mul_zero,mul_one]
    rw [e1,← e2]
    have e3 (θ : ℝ) : G (z + s • e + ((θ-1) * (y+s)) • e) = g ((y+s)*θ) := by
      show G _ = G _
      congr 1
      rw [add_assoc,← add_smul]; congr 2; ring
    simp only [e3]
    ring
  have h1 (t : ℝ) : HasDerivAt φ (h * g (y + t*(M*h))) t := by
    have a : HasDerivAt (fun t : ℝ => y + t*(M*h)) (1*(M*h)) t :=
      ((hasDerivAt_id t).mul_const (M*h)).const_add y
    have b := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 (y + t*(M*h)))
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
    refine ((b.comp t a).const_mul (1/M)).congr_deriv ?_
    field_simp; ring
  have h2 (t : ℝ) : HasDerivAt (fun t => h * g (y + t*(M*h))) (h^2 * (M * D (z + (t*(M*h)) • e))) t := by
    have a : HasDerivAt (fun t : ℝ => y + t*(M*h)) (1*(M*h)) t :=
      ((hasDerivAt_id t).mul_const (M*h)).const_add y
    refine (((hg _).comp t a).const_mul h).congr_deriv ?_
    rw [add_sub_cancel_left]; ring
  have h3 : Continuous fun t : ℝ => h^2 * (M * D (z + (t*(M*h)) • e)) :=
    continuous_const.mul (continuous_const.mul (hD.continuous.comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))))
  have H := se_taylor h1 h2 h3
  have p1 := hφ (M*h)
  have p0 := hφ 0
  simp only [zero_smul,add_zero] at p0
  simp only [φ,one_mul,zero_mul,add_zero] at H
  have g0 : g y = G z := by simp [g]
  beta_reduce
  rw [p1,p0,H,g0,← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

end
end ReinasMalla
