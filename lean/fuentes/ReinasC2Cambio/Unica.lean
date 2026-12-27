import ReinasC2Radios.Traslado
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace ReinasC2Cambio.Unica
open ReinasC2Radios.Traslado ReinasC2Campo ReinasC2Paso
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open Finset Filter Topology Metric
open scoped Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {ζ χ δ : ℝ} {P : ReinasC2Gamma.Carta.Datos A M ζ χ δ}

theorem univariada {a : ℕ → ℝ} {g : ℝ → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun n => a n * t^n) (g t)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  let ρ : ℝ≥0 := ⟨r/2,by positivity⟩
  have hρ : 0 < (ρ:ℝ) := half_pos hr
  have hρ' : (ρ:ℝ) < r := half_lt_self hr
  have ht := hb (y:=(ρ:ℝ)) (by simpa [Real.dist_eq,abs_of_pos hρ] using hρ')
  refine ⟨(ρ:ℝ≥0∞),?_,by exact_mod_cast hρ,?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Real.norm_of_nonneg hρ.le] using ht.summable.norm
  · intro t ht'
    have ht : ‖t‖ < (ρ:ℝ) := ENNReal.coe_lt_coe.mp (mem_emetric_ball_zero_iff.mp ht')
    simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add]
    exact hb (by simpa [dist_zero_right] using ht.trans hρ')

theorem coeficientes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (ha : AnalyticAt ℝ f y) (z : E) (a : ℕ → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun n => a n * t^n) (f (y+t • z))) (n : ℕ) :
    (n.factorial:ℝ) * a n = iteratedFDeriv ℝ n f y (fun _ => z) := by
  obtain ⟨p,r,hp⟩ := ha
  let c := fun k => p k (fun _ => z)
  have hs : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun k => c k * t^k) (f (y+t • z)) := by
    have hh : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).smul_const z
    filter_upwards [hh.eventually (EMetric.ball_mem_nhds _ hp.r_pos)] with t ht
    refine (hp.hasSum ht).congr_fun fun k => ?_
    rw [(p k).map_smul_univ (fun _ => t) (fun _ => z)]
    simp [c, mul_comm]
  have eq := (univariada (g:=fun t => f (y+t • z)) h).eq_formalMultilinearSeries
    (univariada (g:=fun t => f (y+t • z)) hs)
  have ac : a = c := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ eq
  rw [ac,← hp.factorial_smul z n,nsmul_eq_mul]

def coef (u : Origen s) (y : Punto s) (n : ℕ) (i : Fin n → Sitio s) :=
  ∑' j, termino u (esc y) n i j ∅

def todos (u : Origen s) (y z : Punto s) (n : ℕ) :=
  ∑ i, coef u y n i * ∏ j, z (i j)

theorem escala (u : Origen s) (y z : Punto s) (t : ℝ) (n : ℕ) :
    todos u y (t • z) n = todos u y z n * t^n := by
  unfold todos
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by simp [Pi.smul_apply,prod_mul_distrib,mul_left_comm,
    mul_comm,mul_assoc]

theorem simetriaDos {u : Origen s}
    (hsym : ∀ r (i : Fin r → Sitio s) (π : Equiv.Perm (Fin r)), u r (i ∘ π) = u r i)
    (y : Punto s) (i j : Sitio s) :
    coef u y 2 ![i,j] = coef u y 2 ![j,i] := by
  apply tsum_congr
  intro k
  unfold termino
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have h : (Fin.append ![j,i] v) ∘ Equiv.swap (Fin.castAdd k (0:Fin 2)) (Fin.castAdd k 1) = Fin.append ![i,j] v := by
    funext a
    refine Fin.addCases (m:=2) (n:=k) ?_ ?_ a
    · intro t
      fin_cases t <;> simp
    · intro t
      have hn (d : Fin 2) : Fin.natAdd 2 t ≠ Fin.castAdd k d := by
        intro he
        have h' := congrArg Fin.val he
        change 2 + t.val = d.val at h'
        omega
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (hn _) (hn _)]
      simp
  rw [← h,hsym]

theorem diagonal (u : Origen s) (y z : Punto s) :
    todos u y z 2 = ∑ i, ∑ j, coef u y 2 ![i,j] * (z i*z j) := by
  unfold todos
  rw [← (finTwoArrowEquiv (Sitio s)).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  rfl

theorem recupera {u : Origen s} {y : Punto s}
    (hsym : ∀ r (i : Fin r → Sitio s) (π : Equiv.Perm (Fin r)), u r (i ∘ π) = u r i)
    (f : Punto s →L[ℝ] Punto s →L[ℝ] ℝ)
    (hf : ∀ z w, f z w = f w z) (hd : ∀ z, 2*todos u y z 2 = f z z)
    (i j : Sitio s) :
    f (Campo.t {j}) (Campo.t {i}) = H u (esc y) i j ∅ := by
  let a := Campo.t {i}
  let b' := Campo.t {j}
  let q (x z : Punto s) := ∑ i, ∑ j, coef u y 2 ![i,j] * (x i*z j)
  have eq (k l : Sitio s) : q (Campo.t {k}) (Campo.t {l}) = coef u y 2 ![k,l] := by
    simp [q,Campo.t,ite_mul,mul_ite]
  have add : q (a+b') (a+b') = q a a + q a b' + q b' a + q b' b' := by
    simp only [q,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp only [Pi.add_apply]
    ring
  have hh (z) : 2*q z z = f z z := by rw [← hd,diagonal]
  have ht := hh (a+b')
  simp only [add,map_add,ContinuousLinearMap.add_apply,hf a b'] at ht
  have hc : q a b' = coef u y 2 ![i,j] := eq i j
  have hc' : q b' a = coef u y 2 ![i,j] := (eq j i).trans (simetriaDos hsym y j i)
  have hf' : H u (esc y) i j ∅ = 2*coef u y 2 ![i,j] := by simp [H,ReinasC2Radios.Traslado.b,coef]
  rw [hf']
  change f b' a = _
  linarith only [ht,hc,hc',hh a,hh b']

theorem segunda {y : Punto s} (ha : AnalyticAt ℝ (L P) y) (i j : Sitio s) :
    fderiv ℝ (fun x => G P x i) y (Campo.t {j}) =
    fderiv ℝ (fderiv ℝ (L P)) y (Campo.t {j}) (Campo.t {i}) := by
  have hh : (fun x => G P x i) =ᶠ[𝓝 y] fun x => fderiv ℝ (L P) x (Campo.t {i}) := by
    filter_upwards [ha.eventually_analyticAt] with x hx
    exact gradiente P x hx.differentiableAt i
  rw [hh.fderiv_eq, fderiv_clm_apply ha.fderiv.differentiableAt (differentiableAt_const _)]
  simp

end
end ReinasC2Cambio.Unica
