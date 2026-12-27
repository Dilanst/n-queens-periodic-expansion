import ReinasFisica.Gamma
import Mathlib.MeasureTheory.Function.Jacobian

/-! Identificación de la media gamma en la ventana física. La inversión
t = s/y transforma la densidad entera en un múltiplo del núcleo complejo
restringido al eje real. El múltiplo se cancela al condicionar. -/
namespace ReinasFisica.Ventana
open Finset Metric MeasureTheory ReinasRecorte ReinasComponentes.Llegada
open Filter ReinasDoble.Borde ReinasDiscos.Ancla ReinasInserta ReinasFisica.Gamma
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H L : E → ℂ} {r C ε : ℝ} {x : E} {s : ℕ} {D : Fin s → Fin s → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K ρ a b R M : ℝ} {q : ℕ} {F : ℂ → ℂ}

/-- El cambio de variable en la ventana conserva el factor constante
también para la integral de la masa. -/
theorem jacobiano (hs : 0 < s) {y : ℝ} (hy : 0 < y) (U : ℝ → ℂ) :
    |-(s:ℝ)/y^2| • Gamma.peso s (fun t => U ((s:ℝ)/t)) ((s:ℝ)/y) =
      (((s:ℝ) * densidad s s : ℝ) : ℂ) * (nucleo s y * U y) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hdiv : (s:ℝ)/((s:ℝ)/y) = y := div_div_cancel₀ hs'.ne'
  have he : (y-1)*((s:ℝ)/y) - (s:ℝ)*Real.log y =
      -(s:ℝ) * (y⁻¹ + Real.log y - 1) := by field_simp; ring
  simp only [Gamma.peso]
  rw [Complex.real_smul,abs_div,abs_neg,abs_of_pos hs',abs_of_pos (by positivity : 0 < y^2),
    hdiv,cambiaDensidad s hy,he,show y * ((s:ℝ)/y) = s by field_simp,nucleo]
  push_cast
  ring

theorem sustituye (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (U : ℝ → ℂ) :
    (∫ t in intervalo s a b, Gamma.peso s (fun u => U ((s:ℝ)/u)) t) =
      (((s:ℝ) * densidad s s : ℝ) : ℂ) * ∫ y in Set.Icc b a, nucleo s y * U y := by
  let f := fun y : ℝ => (s:ℝ)/y
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have inv (y : ℝ) : f (f y) = y := div_div_cancel₀ hs'.ne'
  have hi : Set.InjOn f (Set.Icc b a) := fun y _ z _ e =>
    (inv y).symm.trans ((congrArg f e).trans (inv z))
  have im : f '' (Set.Icc b a) = intervalo s a b := by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨div_le_div_of_nonneg_left hs'.le (hb.trans_le hy.1) hy.2,
        div_le_div_of_nonneg_left hs'.le hb hy.1⟩
    intro ht
    have ht' : 0 < t := intervaloPos hs ha ht
    refine ⟨f t,⟨?_,?_⟩,inv t⟩
    · have h := div_le_div_of_nonneg_left hs'.le ht' ht.2
      exact (inv b).ge.trans h
    have h := div_le_div_of_nonneg_left hs'.le (div_pos hs' ha) ht.1
    exact h.trans (inv a).le
  have hd : ∀ y ∈ Set.Icc b a, HasDerivWithinAt f (-(s:ℝ)/y^2) (Set.Icc b a) y := by
    intro y hy
    have he := (hasDerivAt_const y (s:ℝ)).div (hasDerivAt_id y) (hb.trans_le hy.1).ne'
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using he
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hi,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy => jacobiano hs (hb.trans_le hy.1) U

theorem masaPos (hs : 0 < s) (hb : 0 < b) (hba : b < a) :
    0 < ∫ t in intervalo s a b, densidad s t := by
  have ha := hb.trans hba
  have hp (t : ℝ) (ht : t ∈ intervalo s a b) : 0 < densidad s t := by
    have ht' : 0 < t := intervaloPos hs ha ht
    unfold densidad
    positivity
  have hi := (densidadUno s).1.mono_set (intervaloPos (b:=b) hs ha)
  have he : 0 ≤ᵐ[volume.restrict (intervalo s a b)] densidad s := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (intervalo s a b) from measurableSet_Icc)]
      with t ht
    exact (hp t ht).le
  have hsub : intervalo s a b ⊆ Function.support (densidad s) :=
    fun _ ht => (hp _ ht).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae he hi,Set.inter_eq_self_of_subset_right hsub,
    intervalo,Real.volume_Icc,ENNReal.ofReal_pos]
  exact sub_pos.mpr (div_lt_div_of_pos_left (by positivity) hb hba)

theorem denominador (hs : 0 < s) (hb : 0 < b) (hba : b < a) :
    (∫ y in Set.Icc b a, nucleo s y) ≠ 0 := by
  have hm : ((∫ t in intervalo s a b, densidad s t : ℝ) : ℂ) =
      (((s:ℝ) * densidad s s : ℝ) : ℂ) * ∫ y in Set.Icc b a, nucleo s y := by
    simpa [Gamma.peso,integral_complex_ofReal] using sustituye hs (hb.trans hba) hb (fun _ => 1)
  intro e
  rw [e,mul_zero] at hm
  exact (Complex.ofReal_ne_zero.mpr (masaPos hs hb hba).ne') hm

theorem normalizada (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (U : ℝ → ℂ)
    (hj : (∫ y in Set.Icc b a, nucleo s y) ≠ 0) :
    (∫ t in intervalo s a b, Gamma.peso s (fun u => U ((s:ℝ)/u)) t) =
      ((∫ t in intervalo s a b, densidad s t : ℝ) : ℂ) *
        media (Set.Icc b a) (nucleo s) U := by
  have hm : ((∫ t in intervalo s a b, densidad s t : ℝ) : ℂ) =
      (((s:ℝ) * densidad s s : ℝ) : ℂ) * ∫ y in Set.Icc b a, nucleo s y := by
    simpa [Gamma.peso,integral_complex_ofReal] using sustituye hs ha hb (fun _ => 1)
  rw [sustituye hs ha hb U,hm,media,mul_assoc,mul_div_cancel₀ _ hj]

theorem integrablePeso (hs : 0 < s) (ha : 0 < a)
    (hf : ContinuousOn F (closedBall 0 R)) (hr : a ≤ R) :
    IntegrableOn (Gamma.peso s (fun u => F ((s:ℝ)/u : ℝ))) (intervalo s a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht' : 0 < t := intervaloPos hs ha ht
  have hm : Set.MapsTo (fun u : ℝ => (((s:ℝ)/u : ℝ) : ℂ)) (intervalo s a b)
      (closedBall 0 R) := by
    intro u hu
    have hu' : 0 < u := intervaloPos hs ha hu
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)/u)]
    refine le_trans ?_ hr
    rw [div_le_iff₀ hu',mul_comm]
    exact (div_le_iff₀ ha).mp hu.1
  have hg : ContinuousAt (fun u : ℝ => (((s:ℝ)/u : ℝ):ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id ht'.ne')
  have hh : ContinuousAt (fun u : ℝ => (densidad s u : ℂ)) t := by
    unfold densidad
    fun_prop
  have hcomp := ContinuousWithinAt.comp (f:=fun u : ℝ => (((s:ℝ)/u : ℝ) : ℂ))
    (s:=intervalo s a b) (x:=t) (hf _ (hm ht)) hg.continuousWithinAt hm
  exact hh.continuousWithinAt.mul hcomp

/-- En una cara física la sustitución determina la constante de
normalización y la integral que se compara con la permanente. -/
theorem compara (hc : Carta H L r C) (hx : x ∈ ball (0:E) r)
    (h : Clase D K ρ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hg : R*ρ < 1) (f : Campos D μ)
    (hf : DifferentiableOn ℂ F (closedBall 0 R)) (hM : 0 ≤ M)
    (hm : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M)
    (hd : DivisibleOrigen q (fun z => parcialesZ D z - F z))
    (hx' : H x = media (Set.Icc b a) (nucleo s) (fun y => F y))
    (he : precio s q K ρ a b R M C ≤ ε) :
    ‖(Hhoja D : ℂ) - H x‖ * (2 * Real.exp C) ≤ ε := by
  have ha' := zero_lt_one.trans ha
  have hR := ha'.trans hr
  have hg' : a*ρ < 1 := by
    by_cases hρ : 0 ≤ ρ
    · exact (mul_le_mul_of_nonneg_right hr.le hρ).trans_lt hg
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha'.le (le_of_not_ge hρ)) zero_lt_one
  have hh : (∫ t in intervalo s a b, Gamma.peso s (fun u => F ((s:ℝ)/u : ℝ)) t) =
       ((∫ t in intervalo s a b, densidad s t : ℝ) : ℂ) * H x := by
    rw [hx']
    exact normalizada h.tam ha' hb (fun y => F y) (denominador h.tam hb (hb'.trans ha))
  have hδ : 0 ≤ costeCentro s q K ρ a R M := by unfold costeCentro; positivity
  have hτ : 0 ≤ cola s a b := by unfold cola; positivity
  have hh' := Gamma.ventana h.tam (show MeasurableSet (intervalo s a b) from measurableSet_Icc)
    (intervaloPos h.tam ha') hδ (integrablePeso h.tam ha' hf.continuousOn hr.le)
    (Gamma.aproxima h ha hr hg f hf hm hd) hh (colaPolinomio ha hb hb' hg' h f)
    (colaMasa s ha hb hb')
  exact (mul_le_mul_of_nonneg_right (hh'.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (superior hc hx) hτ)))
    (by positivity : 0 ≤ 2*Real.exp C)).trans he

/-- A partir de un mismo umbral, los dos costes de la forma c √s se
absorben contra una fracción del descenso exponencial lineal en m. -/
theorem absorbe {g : ℝ} (hg : 0 < g) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k ≤ m → B * Real.sqrt k ≤ g * m := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((B/g)^2)]
    with m hm
  intro k hk
  have h : B/g ≤ Real.sqrt m :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hm))
  have hh : B ≤ Real.sqrt m * g := (div_le_iff₀ hg).mp h
  calc
    _ ≤ Real.sqrt m * g * Real.sqrt k :=
      mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt m * g * Real.sqrt m :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk)) (by positivity)
    _ = _ := by rw [mul_comm (Real.sqrt m) g,mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem potencia (ha : 0 < a) (hr : a < R) {N g : ℝ} (hN : 0 < N)
    (hg : g ≤ -Real.log (a/R)/(2*N)) {m : ℕ} (hq : (m:ℝ) ≤ N*q) (u : ℝ)
    (hu : u ≤ g*m) :
    Real.exp u * (a/R)^q ≤ Real.exp (-(g*m)) := by
  have h : 0 < a/R := div_pos ha (ha.trans hr)
  have hl : Real.log (a/R) < 0 := Real.log_neg h ((div_lt_one (ha.trans hr)).mpr hr)
  have hq' : (m:ℝ)/N ≤ q := by rw [div_le_iff₀ hN,mul_comm]; exact hq
  have h₁ := mul_le_mul_of_nonpos_right hq' hl.le
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 2*N)).mp hg)
    (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  rw [← Real.exp_log h,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have h₃ : (m:ℝ)/N * Real.log (a/R) ≤ -2*(g*m) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hN]
    linarith only [h₂]
  linarith only [hu,h₁,h₃]

theorem exponente {m k : ℕ} {g T : ℝ} (hg : 0 < g) (hT : g ≤ T/4)
    (hk : m ≤ 2*k) {u : ℝ} (hu : u ≤ g*m) :
    Real.exp (-(T*k)) * Real.exp u ≤ Real.exp (-(g*m)) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ 2*k by exact_mod_cast hk) hg.le
  have h₂ := mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hu,h₁,h₂]

/-- El corte q puede fijarse antes de elegir cada menor. Sólo se usa
m ≤ Nq y la dimensión viva k se mantiene entre m/2 y m. -/
theorem uniforme (K ρ C : ℝ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hm : 0 ≤ M) {N : ℝ} (hn : 0 < N) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∀ k q : ℕ,
      m ≤ 2*k → k ≤ m → (m:ℝ) ≤ N*q →
      precio k q K ρ a b R M C ≤ B * Real.exp (-(m/d)) := by
  let T := min (tasa a) (tasa b)
  let g := min (T/4) (-Real.log (a/R)/(2*N))
  have ha' := zero_lt_one.trans ha
  have ht : 0 < T := lt_min (tasaPos ha' (ne_of_gt ha)) (tasaPos hb hb'.ne)
  have hr' := ha'.trans hr
  have hl : Real.log (a/R) < 0 := Real.log_neg (by positivity) ((div_lt_one hr').mpr hr)
  have hg : 0 < g := lt_min (div_pos ht (by norm_num))
    (div_pos (neg_pos.mpr hl) (mul_pos (by norm_num) hn))
  let w := a⁻¹ + b⁻¹
  have hw : 0 < w := by unfold w; positivity
  refine ⟨(1+M+w+w*Real.exp (C+1)) * (2*Real.exp C),g⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [absorbe hg (coste K ρ R),absorbe hg (coste K ρ a)] with m hmR hma
  intro k q hk hkm hq
  let e := Real.exp (-(g*m))
  have h0 : (0:ℝ) ≤ g*m := by positivity
  have hp (u) (hu : u ≤ g*m) : Real.exp u * (a/R)^q ≤ e :=
    potencia ha' hr hn (min_le_right _ _) hq u hu
  have ht' (u) (hu : u ≤ g*m) : Real.exp (-(T*k)) * Real.exp u ≤ e :=
    exponente hg (min_le_left _ _) hk hu
  have h1 : costeCentro k q K ρ a R M ≤ (1+M)*e := by
    have h := hp 0 h0
    rw [Real.exp_zero,one_mul] at h
    unfold costeCentro
    rw [add_mul,add_mul,one_mul]
    exact add_le_add (hp _ (hmR k hkm)) (mul_le_mul_of_nonneg_left h hm)
  have h2 : cola k a b * Real.exp (coste K ρ a * Real.sqrt k) ≤ w*e := by
    change Real.exp (-(T*k)) * w * _ ≤ _
    rw [mul_comm _ w,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht' _ (hma k hkm)) hw.le
  have h3 : cola k a b * Real.exp (C+1) ≤ w*Real.exp (C+1)*e := by
    have h := ht' 0 h0
    rw [Real.exp_zero,mul_one] at h
    change Real.exp (-(T*k)) * w * _ ≤ _
    rw [mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  unfold precio
  refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 h2) h3)
    (by positivity : 0 ≤ 2*Real.exp C)).trans_eq ?_
  rw [div_inv_eq_mul,mul_comm (m:ℝ) g]
  unfold e
  ring

/-- Si q es la parte entera de βm, la misma constante sirve en toda
la máscara, incluso al variar la dimensión del espacio de perturbación. -/
theorem fijo (K ρ C : ℝ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hg : R*ρ < 1) (hm : 0 ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (k : ℕ), m ≤ 2*k → k ≤ m →
    ∀ (D : Fin k → Fin k → ℝ), Clase D K ρ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ], Campos D μ →
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (closedBall 0 R) →
      (∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M) →
      DivisibleOrigen ⌊β*m⌋₊ (fun z => parcialesZ D z - F z) →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (H L : E → ℂ) (r : ℝ),
      Carta H L r C → ∀ x ∈ ball (0:E) r,
      H x = media (Set.Icc b a) (nucleo k) (fun y => F y) →
      ‖(Hhoja D : ℂ) - H x‖ * (2*Real.exp C) ≤ B*Real.exp (-(m/d)) := by
  obtain ⟨B,d,hB,hd,he⟩ := uniforme K ρ C ha hb hb' hr hm
    (show 0 < 2/β by positivity)
  refine ⟨B,d,hB,hd,?_⟩
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/β)]
    with m hcost hsize
  have hq : (m:ℝ) ≤ 2/β * ⌊β*m⌋₊ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hβ]
    linarith only [(div_le_iff₀ hβ).mp hsize,Nat.lt_floor_add_one (β*m)]
  intro k hk hk' D hD Ω _ μ _ f F hf hf' hgerm E _ _ H L r hc x hx hv
  exact compara hc hx hD ha hb hb' hr hg f hf hm hf' hgerm hv (hcost k _ hk hk' hq)

end
end ReinasFisica.Ventana
