import ReinasTerna.Borrado
import ReinasTerna.Pares
import ReinasCorrespondencia.Cauchy

/-! Sobre cada cara se evalúa la MISMA serie en la suma de sus vectores.
El grado se toma antes de pasar a soportes (se permiten etiquetas repetidas). -/
namespace ReinasRetorno.Caras
open Finset Filter Topology Metric ReinasTerna ReinasNexos
open ReinasExtraccion ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T : Finset κ} {f : ℂ → ℂ} {B r : ℝ}

def comunica (T : Finset κ) (u : Finset κ → ℝ) : Prop :=
  ∃ w : Finset κ → ℝ, ∀ R ⊆ T,
    u R = Palabras.serie (T.powerset.erase T) id w R

theorem recoge {ι : Type} (A : Finset ι) (v : ι → Finset κ) (w : ι → ℝ)
    (h : ∀ i ∈ A, v i ∈ T.powerset.erase T) :
    comunica T (Palabras.serie A v w) := by
  refine ⟨fun U => ∑ i ∈ A, if v i = U then w i else 0,?_⟩
  intro R _
  unfold Palabras.serie
  calc
    _ = ∑ i ∈ A, ∑ U ∈ T.powerset.erase T, if U ⊆ R then
          (if v i = U then w i else 0) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem (v i) (h i hi)]
      · simp
      · intro W _ hW; simp [Ne.symm hW]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun U _ => ?_
      by_cases hu : U ⊆ R <;> simp [hu]

theorem aditiva (l : κ → ℝ) (h : 1 < T.card) :
    comunica T (fun R => ∑ x ∈ R, l x) := by
  have hh (x : κ) (hx : x ∈ T) : ({x} : Finset κ) ∈ T.powerset.erase T := by
    refine mem_erase.mpr ⟨fun he => ?_,mem_powerset.mpr (singleton_subset_iff.mpr hx)⟩
    rw [← he,card_singleton] at h
    exact lt_irrefl _ h
  obtain ⟨w,hw⟩ := recoge T (fun x => {x}) l hh
  refine ⟨w,fun R hR => ?_⟩
  rw [← hw R hR]
  unfold Palabras.serie
  simp only [singleton_subset_iff,← sum_filter]
  exact sum_congr (by ext i; simp [and_iff_right_of_imp (fun hi => hR hi)]) fun _ _ => rfl

theorem palabra {q : ℕ} (p : ContinuousMultilinearMap ℂ (fun _ : Fin q => E) ℂ)
    (v : κ → E) (hq : q < T.card) :
    comunica T (fun R => (p (fun _ => ∑ i ∈ R, v i)).re) := by
  let s := fun r : Fin q → κ => univ.image r
  let w := fun r : Fin q → κ => (p fun i => v (r i)).re
  let A := Fintype.piFinset (fun _ : Fin q => T)
  have ha (r : Fin q → κ) (hr : r ∈ A) : s r ∈ T.powerset.erase T := by
    have hq' : (s r).card ≤ q := card_image_le.trans (by simp)
    refine mem_erase.mpr ⟨fun e => ?_, mem_powerset.mpr ?_⟩
    · rw [e] at hq'; omega
    · exact image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp hr i
  obtain ⟨b,hb⟩ := recoge A s w ha
  refine ⟨b,fun R hR => ?_⟩
  have hset : Fintype.piFinset (fun _ : Fin q => R) = A.filter (fun r => s r ⊆ R) := by
    ext r
    simp only [A,Fintype.mem_piFinset,mem_filter,s,image_subset_iff,mem_univ,true_implies]
    exact ⟨fun he => ⟨fun i => hR (he i),he⟩,fun x => x.2⟩
  have hh : p (fun _ => ∑ i ∈ R, v i) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin q => R), p (fun i => v (r i)) :=
    p.map_sum_finset (fun _ => v) (fun _ => R)
  change (p (fun _ => ∑ i ∈ R, v i)).re = _
  rw [← hb R hR,hh,Complex.re_sum,hset,sum_filter]
  rfl

theorem agrega {u v : Finset κ → ℝ} (hu : comunica T u) (hv : comunica T v) :
    comunica T (fun R => u R + v R) := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨p,hp⟩ := hv
  refine ⟨fun R => w R + p R,fun R hR => ?_⟩
  change u R + v R = _
  rw [hw R hR,hp R hR]
  unfold Palabras.serie
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

theorem acumula (u : ℕ → Finset κ → ℝ) (m : ℕ)
    (h : ∀ q < m, comunica T (u q)) :
    comunica T (fun R => ∑ q ∈ range m, u q R) := by
  induction m with
  | zero => exact ⟨fun _ => 0,fun R _ => by simp [Palabras.serie]⟩
  | succ m ih =>
    simp_rw [sum_range_succ]
    exact agrega (ih fun q hq => h q (by omega)) (h m (by omega))

theorem recta {g : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt g p 0) (v : E) (q : ℕ) :
    jet (fun z : ℂ => g (z • v)) q = p q (fun _ => v) := by
  let A : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.continuous.tendsto 0
  have hf : HasFPowerSeriesAt (fun z => g (A z)) (p.compContinuousLinearMap A) 0 := by
    refine hasFPowerSeriesAt_iff.mpr ?_
    filter_upwards [hA.eventually hp.eventually_hasSum] with z hz
    simp only [zero_add] at hz ⊢
    simp_rw [← FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    exact hz
  change jet (fun z => g (A z)) q = _
  rw [coefDeJet hf]
  change p q (fun _ => A 1) = _
  simp [A]

theorem resto (h : 2 ≤ r) (hb : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (he : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) (j : ℕ) :
    |(f 1).re - ∑ q ∈ range j, (jet f q).re| ≤ 2 * B * (1/r)^j := by
  have hr : 0 < r := by linarith
  let d : NNReal := ⟨r,hr.le⟩
  have hd : 0 < d := hr
  have h1 : (1:ℂ) ∈ EMetric.ball 0 (d:ENNReal) := by
    rw [Metric.emetric_ball_nnreal,Metric.mem_ball,dist_zero_right,norm_one]
    change (1:ℝ) < r; linarith
  have hs := hf.hasFPowerSeriesOnBall (R:=d) hd
  have hsum : HasSum (fun q => (jet f q).re) (f 1).re := by
    have hx := hs.hasSum h1
    rw [zero_add] at hx
    simp_rw [coefDeJet hs.hasFPowerSeriesAt]
    exact Complex.hasSum_re hx
  have hq : 1/r ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (B*(1/r)^j)
  have ht := (hasSum_nat_add_iff' j).mpr hsum
  rw [← Real.norm_eq_abs]
  refine (ht.norm_le_of_bounded hg ?_).trans_eq (by norm_num; ring)
  intro k
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((cauchyDeJet hr hf he (k+j)).trans ?_)
  rw [pow_add,show B/(r^k*r^j) = B*(1/r)^j*(1/r)^k by
    simp only [div_pow,one_pow,div_eq_mul_inv,mul_inv_rev]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq k) (by positivity)

/-- La suma sobre etiquetas repetidas se reorganiza antes de acotar.
El desarrollo es el mismo para las subcaras y la cara completa. -/
theorem comun {g : E → ℂ} (hg : AnalyticAt ℂ g 0) (v : κ → E)
    (l : κ → ℝ) (h : 1 < T.card) :
    comunica T (fun R => (∑ i ∈ R, l i) +
      ∑ q ∈ range T.card, (jet (fun z : ℂ => g (z • ∑ i ∈ R, v i)) q).re) := by
  obtain ⟨p,hp⟩ := hg
  refine agrega (aditiva l h) (acumula
      (fun q R => (jet (fun z : ℂ => g (z • ∑ i ∈ R, v i)) q).re) T.card ?_)
  intro q hq
  simp_rw [recta hp]
  exact palabra (p q) v hq

variable {s D k c : ℝ}

/-- De la bola de escalado común al disco escalar de cada subprescripción.
La constante k se refiere a UN vector de borrado. -/
theorem disco (v : κ → E) (hv : ∀ i ∈ T, ‖v i‖ ≤ k) (hk : 0 < k)
    (hs : 0 < s) (hD : 2*k ≤ c*D) (hd : 0 < D)
    (ht : 0 < T.card) {R : Finset κ} (hr : R ⊆ T) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (s/(T.card*D))) :
    z • ∑ i ∈ R, v i ∈ ball (0:E) (c*s) := by
  have hj : (0:ℝ) < T.card := by exact_mod_cast ht
  rw [mem_closedBall,dist_zero_right] at hz
  rw [mem_ball,dist_zero_right,norm_smul]
  have h₁ : ‖∑ i ∈ R,v i‖ ≤ (T.card:ℝ)*k := by
    refine (norm_sum_le R v).trans ((sum_le_sum (g := fun _ => k) (fun i hi => hv i (hr hi))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hr)) hk.le
  refine (mul_le_mul hz h₁ (norm_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (T.card:ℝ)*D)]
  have h₂ := mul_lt_mul_of_pos_left (show k < c*D by linarith) (mul_pos hs hj)
  linarith only [h₂]

/-- Une el logaritmo aditivo y el resto firmado en todas las caras.
δ es el error relativo de la identidad de inclusiones. -/
theorem logaritmo {P : Finset κ → ℝ} (a : κ → ℝ) (ha : ∀ i ∈ T, 0 < a i)
    {R : Finset κ} (hr : R ⊆ T) {u δ ε : ℝ}
    (he : P R = (∏ i ∈ R, a i) * Real.exp u * (1 + δ))
    (hδ : |δ| ≤ ε) (hε : ε ≤ 1/2) :
    |Real.log (P R) - ((∑ i ∈ R, Real.log (a i)) + u)| ≤ 2*ε := by
  have hp : 0 < ∏ i ∈ R, a i := prod_pos fun i hi => ha i (hr hi)
  have hd : 0 < 1 + δ := by linarith only [hε,(abs_le.mp hδ).1]
  have hlog := ReinasTerna.Pares.logPaso hd zero_lt_one ((abs_nonneg _).trans hδ)
    hε (by simpa using hδ)
  rw [he,Real.log_mul (mul_pos hp (Real.exp_pos u)).ne' hd.ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_prod R a (fun i hi => (ha i (hr hi)).ne'),add_sub_cancel_left]
  simpa using hlog

theorem aproxima {P : Finset κ → ℝ} (a : κ → ℝ) (ha : ∀ i ∈ T, 0 < a i)
    (v : κ → E) (g : E → ℂ)
    (hb : 0 ≤ B) (hs : 1 ≤ s) (hk : 0 < k) (hc : 0 < c)
    (hD : 2*k ≤ c*D) (hd : 0 < D) (hj : 1 < T.card)
    (hcorte : 2*(T.card:ℝ)*D ≤ s)
    (hv : ∀ i ∈ T, ‖v i‖ ≤ k)
    (hg : AnalyticOnNhd ℂ g (ball 0 (c*s)))
    (hn : ∀ x ∈ ball (0:E) (c*s), ‖g x‖ ≤ B*s)
    (hε : B*Real.exp (-(s/D)) ≤ 1/2)
    (hp : ∀ R ⊆ T, ∃ δ : ℝ, |δ| ≤ B*Real.exp (-(s/D)) ∧
      P R = (∏ i ∈ R, a i) * Real.exp (g (∑ i ∈ R, v i)).re * (1+δ)) :
    Borrado.Aproxima T (fun R => Real.log (P R)) (2*B) D s := by
  have hs' := zero_lt_one.trans_le hs
  have hj' := Nat.lt_trans (by decide : 0 < 1) hj
  have ha0 : AnalyticAt ℂ g 0 := hg 0 (mem_ball_self (mul_pos hc hs'))
  obtain ⟨w,hw⟩ := comun ha0 v (fun i => Real.log (a i)) hj
  refine ⟨w,fun R hr => ?_⟩
  let x := ∑ i ∈ R, v i
  let r := s / (T.card*D)
  let F := fun z : ℂ => g (z • x)
  have hrad : 2 ≤ r := (le_div_iff₀
    (mul_pos (Nat.cast_pos.mpr hj') hd)).mpr (by linarith only [hcorte])
  have hmem : Set.MapsTo (fun z : ℂ => z • x) (closedBall 0 r) (ball 0 (c*s)) :=
    fun _ hz => disco v hv hk hs' hD hd hj' hr hz
  have hf : DifferentiableOn ℂ F (closedBall 0 r) :=
    hg.differentiableOn.comp (show DifferentiableOn ℂ (fun z : ℂ => z • x) _ from (differentiable_id.smul (differentiable_const x)).differentiableOn) hmem
  have ht := resto hrad (mul_nonneg hb hs'.le) hf
    (fun z hz => hn _ (hmem (by rw [mem_closedBall,dist_zero_right,hz]))) T.card
  have hu : 1/r = T.card*D/s := by rw [one_div]; exact inv_div _ _
  rw [hu,show F 1 = g x by simp [F]] at ht
  obtain ⟨δ,hδ,he⟩ := hp R hr
  have hlog := logaritmo a ha hr he hδ hε
  rw [← hw R hr]
  let b := ∑ i ∈ R, Real.log (a i)
  let z := ∑ q ∈ range T.card, (jet F q).re
  change |Real.log (P R) - (b + z)| ≤ _
  have h₁ : |Real.log (P R) - (b + z)| ≤
      |Real.log (P R) - (b + (g x).re)| + |(g x).re - z| := by
    rw [show Real.log (P R) - (b+z) =
      (Real.log (P R) - (b + (g x).re)) + ((g x).re - z) by ring]
    exact abs_add_le _ _
  refine h₁.trans ((add_le_add hlog ht).trans ?_)
  have h₂ := mul_le_mul_of_nonneg_right hs (mul_nonneg hb (Real.exp_pos (-(s/D))).le)
  linarith only [h₂]

end
end ReinasRetorno.Caras
