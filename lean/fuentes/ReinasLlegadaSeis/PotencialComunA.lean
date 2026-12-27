import ReinasLlegadaSeis.MasasComunes

/-!
# Potencial común · Parte A. Logaritmo analítico y cotas de matrices

Lemas generales, sin nada propio de la máscara.

* `pcLogaritmo`: una función analítica y sin ceros en una bola tiene logaritmo analítico en toda la bola.
* `pcMitad`: cota de Borel y Carathéodory en la mitad del radio, desde el centro.
* `pcLogAcotado`: las dos cosas juntas, con cotas del módulo por arriba y por abajo.
* `pcInversa`: una matriz con respuesta acotada en norma del máximo es invertible y las filas de la inversa
  están acotadas.
* `pcDet`: el determinante no pasa del producto de las sumas de filas.
-/

namespace ReinasLlegadaSeis
open Finset Metric
open ReinasDoble.Equilibrio (filasC)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

section Logaritmo
variable {m : ℕ} {f : (Fin m → ℂ) → ℂ} {r : ℝ}

theorem pcSegmento {y : Fin m → ℂ} (hy : y ∈ ball (0:Fin m → ℂ) r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (t:ℂ) • y ∈ ball (0:Fin m → ℂ) r := by
  rw [mem_ball_zero_iff] at hy ⊢
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy

/-- El logaritmo se define integrando la derivada logarítmica en cada rayo. -/
theorem pcLogaritmo (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hn : ∀ y ∈ ball (0:Fin m → ℂ) r, f y ≠ 0) :
    ∃ l : (Fin m → ℂ) → ℂ, AnalyticOnNhd ℂ l (ball 0 r) ∧
      (∀ y ∈ ball (0:Fin m → ℂ) r, Complex.exp (l y) = f y) ∧
      (0 < r → l 0 = Complex.log (f 0)) := by
  let B := ball (0:Fin m → ℂ) r
  let c : ℝ → ℝ := fun t => (Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcI (t : ℝ) : c t ∈ Set.Icc (0:ℝ) 1 := (Set.projIcc (0:ℝ) 1 zero_le_one t).2
  have hcid {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : c t = t := by
    simp only [c,Set.projIcc_of_mem zero_le_one ht]
  let h : B → ℝ → ℂ := fun x t => fderiv ℂ f ((c t:ℂ) • x.1) x.1 / f ((c t:ℂ) • x.1)
  have hh : Continuous (Function.uncurry h) := by
    have hp : Continuous fun p : B × ℝ => ((c p.2:ℝ):ℂ) • p.1.1 :=
      (Complex.continuous_ofReal.comp (hc.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)
    have hm (p : B × ℝ) : ((c p.2:ℝ):ℂ) • p.1.1 ∈ B := pcSegmento p.1.2 (hcI _)
    exact ((hf.fderiv.continuousOn.comp_continuous hp hm).clm_apply
      (continuous_subtype_val.comp continuous_fst)).div (hf.continuousOn.comp_continuous hp hm)
      fun p => hn _ (hm p)
  let l : (Fin m → ℂ) → ℂ := fun y => if hy : y ∈ B then Complex.log (f 0) + ∫ t in (0:ℝ)..1, h ⟨y,hy⟩ t else 0
  have hl (x : B) : l x.1 = Complex.log (f 0) + ∫ t in (0:ℝ)..1, h x t := dif_pos x.2
  have hlc : ContinuousOn l B := by
    rw [continuousOn_iff_continuous_restrict]
    have he : B.restrict l = fun x : B => Complex.log (f 0) + ∫ t in (0:ℝ)..1, h x t := funext hl
    rw [he]
    haveI : LocallyCompactSpace B := isOpen_ball.locallyCompactSpace
    exact continuous_const.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh 0 1)
  have hexp : ∀ y ∈ B, Complex.exp (l y) = f y := by
    intro y hy
    let x : B := ⟨y,hy⟩
    have h0 : (0:Fin m → ℂ) ∈ B := mem_ball_self ((norm_nonneg y).trans_lt (mem_ball_zero_iff.mp hy))
    have hx : Continuous (h x) := hh.comp (Continuous.prodMk_right x)
    let F : ℝ → ℂ := fun t => ∫ u in (0:ℝ)..t, h x u
    have hF (t : ℝ) : HasDerivAt F (h x t) t :=
      intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
        hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
    let p : ℝ → ℂ := fun t => f ((t:ℂ) • y) * Complex.exp (-F t)
    have hp : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt p 0 t := by
      intro t ht
      have hty := pcSegmento hy ht
      have h1 : HasDerivAt (fun u : ℂ => u • y) ((1:ℂ) • y) (t:ℂ) := (hasDerivAt_id _).smul_const y
      have h2 : HasDerivAt (fun u : ℂ => f (u • y)) (fderiv ℂ f ((t:ℂ) • y) ((1:ℂ) • y)) (t:ℂ) :=
        (hf _ hty).differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) h1
      have h2' : HasDerivAt (fun u : ℝ => f ((u:ℂ) • y)) (fderiv ℂ f ((t:ℂ) • y) ((1:ℂ) • y)) t :=
        h2.comp_ofReal
      have h3 := h2'.mul (hF t).neg.cexp
      have hxt : h x t * f ((t:ℂ) • y) = fderiv ℂ f ((t:ℂ) • y) y := by
        simp only [h,x,hcid ht]
        exact div_mul_cancel₀ _ (hn _ hty)
      convert h3 using 1
      rw [one_smul]
      linear_combination Complex.exp (-F t) * hxt
    have hk := constant_of_has_deriv_right_zero (f:=p) (a:=0) (b:=1)
      (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hp t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one,le_rfl⟩
    simp only [p,F,Complex.ofReal_one,one_smul,Complex.ofReal_zero,zero_smul,intervalIntegral.integral_same,
      neg_zero,Complex.exp_zero,Complex.exp_neg,inv_one,mul_one] at hk
    rw [hl x,Complex.exp_add,Complex.exp_log (hn 0 h0),← hk]
    field_simp
  refine ⟨l,?_,hexp,?_⟩
  · intro y hy
    have hy' : B ∈ 𝓝 y := isOpen_ball.mem_nhds hy
    have hs : ∀ᶠ z in 𝓝 y, ‖l z - l y‖ < Real.pi := by
      have := (hlc.continuousAt hy').sub (continuousAt_const (y:=l y))
      have h1 := this.norm.eventually (gt_mem_nhds (by simpa using Real.pi_pos : ‖l y - l y‖ < Real.pi))
      exact h1
    have he : (fun z => l y + Complex.log (f z / f y)) =ᶠ[𝓝 y] l := by
      filter_upwards [hs,hy'] with z hz hz'
      have hu := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
      rw [← hexp z hz',← hexp y hy,← Complex.exp_sub,Complex.log_exp hu.1 hu.2.le]
      ring
    refine AnalyticAt.congr ?_ he
    refine analyticAt_const.add (AnalyticAt.clog ((hf y hy).div analyticAt_const (hn y hy)) ?_)
    rw [div_self (hn y hy)]
    exact Complex.one_mem_slitPlane
  · intro hr
    have h0 : (0:Fin m → ℂ) ∈ B := mem_ball_self hr
    have hz : (fun t => h ⟨0,h0⟩ t) = fun _ => 0 := by
      funext t
      simp [h]
    rw [hl ⟨0,h0⟩]
    simp only [hz,intervalIntegral.integral_zero,add_zero]

/-- En la mitad del radio, el módulo no pasa del doble de una cota de la parte real. -/
theorem pcMitad {g : ℂ → ℂ} {A : ℝ} (hg : DifferentiableOn ℂ g (ball 0 2)) (h0 : g 0 = 0)
    (hA : ∀ z ∈ ball (0:ℂ) 2, (g z).re < A) : ‖g 1‖ ≤ 2*A := by
  have hz : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have h1 : (1:ℂ) ∈ ball (0:ℂ) 2 := by simp
  have hpos : 0 < A := by simpa [h0] using hA 0 hz
  have hsq (w : ℂ) (hw : w.re < A) : ‖w‖ < ‖2*(A:ℂ)-w‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat]
    nlinarith
  have hne (z) (hz : z ∈ ball (0:ℂ) 2) : 2*(A:ℂ)-g z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hsq _ (hA z hz)))
  let p := fun z => g z / (2*(A:ℂ)-g z)
  have hp0 : p 0 = 0 := by simp [p,h0]
  have hd : DifferentiableOn ℂ p (ball 0 2) := hg.div ((differentiableOn_const _).sub hg) hne
  have hm : Set.MapsTo p (ball 0 2) (ball (p 0) 1) := by
    intro z hz
    rw [hp0,mem_ball_zero_iff,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hne z hz))).mpr (hsq _ (hA z hz))
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm h1
  rw [hp0,dist_zero_right,dist_zero_right,norm_one,mul_one,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (hne 1 h1))] at hh
  have h2 := norm_sub_le (2*(A:ℂ)) (g 1)
  rw [norm_mul,Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg hpos.le] at h2
  linarith

/-- Logaritmo analítico con cota en la bola de radio mitad. -/
theorem pcLogAcotado {a : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 8))
    (hn : ∀ y ∈ ball (0:Fin m → ℂ) 8, f y ≠ 0) (ha : ∀ y ∈ ball (0:Fin m → ℂ) 8, |Real.log ‖f y‖| ≤ a) :
    ∃ l : (Fin m → ℂ) → ℂ, AnalyticOnNhd ℂ l (ball 0 8) ∧
      (∀ y ∈ ball (0:Fin m → ℂ) 8, (l y).re = Real.log ‖f y‖) ∧
      ∀ y, ‖y‖ ≤ 4 → ‖l y‖ ≤ 5*a + 6 := by
  obtain ⟨l,hl,he,h0⟩ := pcLogaritmo hf hn
  have hre : ∀ y ∈ ball (0:Fin m → ℂ) 8, (l y).re = Real.log ‖f y‖ := fun y hy => by
    rw [← he y hy,Complex.norm_exp,Real.log_exp]
  refine ⟨l,hl,hre,fun y hy => ?_⟩
  have hc : (0:Fin m → ℂ) ∈ ball (0:Fin m → ℂ) 8 := mem_ball_self (by norm_num)
  have h1 : ‖l 0‖ ≤ a + 4 := by
    rw [h0 (by norm_num)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [Complex.log_re]
      exact ha 0 hc
    · rw [Complex.log_im]
      exact (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  have hm {z : ℂ} (hz : z ∈ ball (0:ℂ) 2) : z • y ∈ ball (0:Fin m → ℂ) 8 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul]
    have := mul_le_mul hz.le hy (norm_nonneg _) (by norm_num)
    have h' : ‖z‖ * ‖y‖ ≤ ‖z‖*4 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    linarith
  have h2 := pcMitad (g:=fun z => l (z • y) - l 0) (A:=2*a+1) ?_ (by simp) ?_
  · simp only [one_smul] at h2
    have h3 := norm_add_le (l y - l 0) (l 0)
    rw [sub_add_cancel] at h3
    linarith
  · refine DifferentiableOn.sub_const ?_ _
    intro z hz
    exact ((hl _ (hm hz)).differentiableAt.comp z (differentiableAt_id.smul_const y)).differentiableWithinAt
  · intro z hz
    rw [Complex.sub_re,hre _ (hm hz),hre 0 hc]
    have h3 := (abs_le.mp (ha _ (hm hz))).2
    have h4 := (abs_le.mp (ha _ hc)).1
    linarith

end Logaritmo

section Matrices
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} {H : ℝ}

/-- La respuesta en norma del máximo da el determinante no nulo y las filas de la inversa. -/
theorem pcInversa (h : ∀ (v : ι → ℂ) (β : ℝ), 0 ≤ β → (∀ i, ‖G.mulVec v i‖ ≤ β) → ∀ i, ‖v i‖ ≤ H*β) :
    G.det ≠ 0 ∧ filasC G⁻¹ H := by
  have hd : G.det ≠ 0 := by
    intro h0
    obtain ⟨v,hv,hG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    funext i
    have := h v 0 le_rfl (fun i => by simp [hG]) i
    rw [mul_zero] at this
    exact norm_le_zero_iff.mp this
  refine ⟨hd,fun i => ?_⟩
  let b : ι → ℂ := fun j => if G⁻¹ i j = 0 then 0 else (starRingEnd ℂ) (G⁻¹ i j) / (‖G⁻¹ i j‖:ℂ)
  have hb (j) : ‖b j‖ ≤ 1 := by
    unfold b
    split_ifs with h0
    · simp
    · rw [norm_div,RCLike.norm_conj,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr h0)]
  have he (j) : G⁻¹ i j * b j = (‖G⁻¹ i j‖:ℂ) := by
    unfold b
    split_ifs with h0
    · simp [h0]
    · rw [← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      have : (‖G⁻¹ i j‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      rw [Complex.ofReal_pow,pow_two,mul_div_assoc,div_self this,mul_one]
  have h1 := h (G⁻¹.mulVec b) 1 zero_le_one (fun j => by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
    exact hb j) i
  have h2 : G⁻¹.mulVec b i = ((∑ j, ‖G⁻¹ i j‖ : ℝ) : ℂ) := by
    change ∑ j, G⁻¹ i j * b j = _
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun j _ => he j
  rw [h2,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),mul_one] at h1
  exact h1

/-- Cota del determinante por las sumas de filas. -/
theorem pcDet (h : filasC G H) : ‖G.det‖ ≤ H^(Fintype.card ι) := by
  rw [← Matrix.det_transpose,Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have h1 (σ : Equiv.Perm ι) : ‖Equiv.Perm.sign σ • ∏ i, G.transpose (σ i) i‖ = ∏ i, ‖G i (σ i)‖ := by
    rw [← norm_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [h1]
  calc
    ∑ σ : Equiv.Perm ι, ∏ i, ‖G i (σ i)‖ ≤ ∑ p : ι → ι, ∏ i, ‖G i (p i)‖ := by
      have hi : Function.Injective (fun σ : Equiv.Perm ι => (σ : ι → ι)) := DFunLike.coe_injective
      rw [← sum_image (g:=fun σ : Equiv.Perm ι => (σ : ι → ι)) (f:=fun p : ι → ι => ∏ i, ‖G i (p i)‖)
        (fun a _ b _ h => hi h)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _
    _ = ∏ i, ∑ j, ‖G i j‖ := by
      rw [prod_univ_sum,Fintype.piFinset_univ]
    _ ≤ ∏ _i : ι, H := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => h i
    _ = H^(Fintype.card ι) := by rw [prod_const,card_univ]

/-- Logaritmo del determinante acotado por el número de líneas. -/
theorem pcLogDet {c : ℝ} (hd : G.det ≠ 0) (hH : 1 ≤ H) (h : filasC G H) (h' : filasC G⁻¹ H)
    (hc : Real.log H ≤ c) : |Real.log ‖G.det‖| ≤ (Fintype.card ι)*c := by
  have hp : 0 < ‖G.det‖ := norm_pos_iff.mpr hd
  have hH' : 0 < H := one_pos.trans_le hH
  have h1 := Real.log_le_log hp (pcDet h)
  have h2 := Real.log_le_log (norm_pos_iff.mpr (by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv']; exact inv_ne_zero hd)) (pcDet h')
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv',norm_inv,Real.log_inv,Real.log_pow] at h2
  rw [Real.log_pow] at h1
  have h3 : ((Fintype.card ι:ℕ):ℝ)*Real.log H ≤ (Fintype.card ι)*c :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

end Matrices

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.pcLogAcotado
#print axioms ReinasLlegadaSeis.pcLogDet
