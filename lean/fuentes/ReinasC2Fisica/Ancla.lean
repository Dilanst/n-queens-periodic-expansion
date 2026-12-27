import ReinasC2Mixtas

/-! Artículo 6, A4a. La variable de la hoja se conserva en toda la
integral. Sólo se aplica la dilatación a la variable radial real. -/
namespace ReinasC2Fisica.Ancla
open Finset Metric MeasureTheory ReinasRecorte ReinasComponentes.Llegada
open Filter ReinasDoble.Borde ReinasDiscos.Ancla ReinasInserta ReinasFisica.Gamma
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2200

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {z : ℂ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K ρ a b R M J C : ℝ} {q : ℕ} {F : ℂ → ℂ}
    {W : Set ℝ} {δ η τ : ℝ} {S : ℝ → ℂ} {v : ℂ}

theorem centroEn (hw : MeasurableSet W) (hw' : W ⊆ Set.Ioi 0)
    (hd : 0 ≤ δ) (hi : IntegrableOn (ReinasFisica.Gamma.peso s S) W)
    (hc : ∀ t ∈ W, ‖parcialesZ D ((((s:ℝ)/t : ℝ):ℂ)*z) - S t‖ ≤ δ) :
    ‖(∫ t in W, integrando D z t) - ∫ t in W, ReinasFisica.Gamma.peso s S t‖ ≤ δ := by
  have hf := (integrableDisco D z).mono_set hw'
  have hg := (densidadUno s).1.mono_set hw'
  rw [← integral_sub hf hi]
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (Integrable.norm (Integrable.sub hf hi)) (Integrable.mul_const hg δ)
      hw ?_).trans ?_)
  · intro t ht
    have ht' : 0 < t := hw' ht
    have hnn : 0 ≤ densidad s t := by unfold densidad; positivity
    have he : integrando D z t = (densidad s t : ℂ) * parcialesZ D ((((s:ℝ)/t : ℝ):ℂ)*z) := by
      unfold integrando parcialesZ
      rw [mul_sum]
      refine sum_congr rfl fun U _ => ?_
      push_cast
      ring
    change ‖integrando D z t - ReinasFisica.Gamma.peso s S t‖ ≤ densidad s t * δ
    rw [he,ReinasFisica.Gamma.peso,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hc t ht) hnn
  rw [integral_mul_const]
  have hnn : 0 ≤ (∫ t in Set.Ioi 0 \ W, densidad s t) := by
    apply setIntegral_nonneg (measurableSet_Ioi.diff hw)
    intro t ht
    have ht' : 0 < t := ht.1
    unfold densidad
    positivity
  rw [integral_diff hw (densidadUno s).1 hw',(densidadUno s).2] at hnn
  exact mul_le_of_le_one_left hd (sub_nonneg.mp hnn)

/-- Se distingue el error dentro de la ventana, la cola de la integral
del polinomio y el coste de condicionar la densidad gamma. -/
theorem ventanaEn (hw : MeasurableSet W) (hw' : W ⊆ Set.Ioi 0)
    (hd : 0 ≤ δ) (hi : IntegrableOn (ReinasFisica.Gamma.peso s S) W)
    (hc : ∀ t ∈ W, ‖parcialesZ D ((((s:ℝ)/t : ℝ):ℂ)*z) - S t‖ ≤ δ)
    (hm : (∫ t in W, ReinasFisica.Gamma.peso s S t) = ((∫ t in W, densidad s t : ℝ) : ℂ) * v)
    (hp : (∫ t in Set.Ioi 0 \ W, ‖integrando D z t‖) ≤ η)
    (ht : (∫ t in Set.Ioi 0 \ W, densidad s t) ≤ τ) :
    ‖polDisco D z - v‖ ≤ δ + η + τ * ‖v‖ := by
  let w := ∫ t in Set.Ioi 0 \ W, densidad s t
  have hw0 : 0 ≤ w := by
    apply setIntegral_nonneg (measurableSet_Ioi.diff hw)
    intro t ht'
    have ht'' : 0 < t := ht'.1
    unfold densidad
    positivity
  have hw1 : w = 1 - ∫ t in W, densidad s t := by
    unfold w
    rw [integral_diff hw (densidadUno s).1 hw',(densidadUno s).2]
  have he : polDisco D z - v =
      ((∫ t in W, integrando D z t) - ∫ t in W, ReinasFisica.Gamma.peso s S t) +
      (∫ t in Set.Ioi 0 \ W, integrando D z t) - (w:ℂ) * v := by
    rw [hm,hw1,integral_diff hw (integrableDisco D z) hw',polEnGamma D z,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (centroEn hw hw' hd hi hc) ((norm_integral_le_integral_norm _).trans hp))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- El radio J de la hoja entra en el crecimiento, no en la tasa gamma. -/
theorem colaEn (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) (hj : 0 < J)
    (hg : a*(J*ρ) < 1) (hd : Clase D K ρ) (f : Campos D μ) (hz : ‖z‖ ≤ J) :
    (∫ t in Set.Ioi 0 \ intervalo s a b, ‖integrando D z t‖) ≤
      cola s a b * Real.exp (coste (J*K) (J*ρ) a * Real.sqrt s) := by
  have ha' := zero_lt_one.trans ha
  have heq : coste (J*K) (J*ρ) a = coste K ρ (a*J) := by unfold coste; rw [mul_assoc,mul_assoc]
  rw [heq]
  have hg' : (a*J)*ρ < 1 := by rwa [mul_assoc]
  have he := dilata (s:=s) ha hb hb' (fun r t => ‖integrando D ((r:ℂ)*z) t‖)
    (fun _ _ _ _ => norm_nonneg _) (fun r _ => Integrable.norm (integrableDisco D ((r:ℂ)*z)))
    (fun r hr t ht => by simpa using dilataGamma D z hr ht)
    (Real.exp (coste K ρ (a*J) * Real.sqrt s))
    (crecimientoGamma hd (mul_pos ha' hj).le hg' f ((a:ℂ)*z) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
      exact mul_le_mul_of_nonneg_left hz ha'.le))
    (crecimientoGamma hd (mul_pos ha' hj).le hg' f ((b:ℂ)*z) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
      exact mul_le_mul (hb'.trans ha).le hz (norm_nonneg _) ha'.le))
  simpa using he

theorem aproximaEn (h : Clase D K ρ) (ha : 1 < a) (hr : a < R) (hj : 0 < J)
    (hg : R*(J*ρ) < 1) (f : Campos D μ) (hz : ‖z‖ ≤ J)
    (hf : DifferentiableOn ℂ F (closedBall 0 (R*J)))
    (hm : ∀ u : ℂ, ‖u‖ = R*J → ‖F u‖ ≤ M)
    (hd : DivisibleOrigen q (fun u => parcialesZ D u - F u))
    (t : ℝ) (ht : t ∈ intervalo s a b) :
    ‖parcialesZ D ((((s:ℝ)/t : ℝ):ℂ)*z) - F ((((s:ℝ)/t : ℝ):ℂ)*z)‖ ≤
      costeCentro s q (J*K) (J*ρ) a R M := by
  have ha' := zero_lt_one.trans ha
  have hp : 0 < t := intervaloPos h.tam ha' ht
  have ht' : (s:ℝ)/t ≤ a := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ ha').mp ht.1
  have hw : ‖((((s:ℝ)/t : ℝ):ℂ)*z)‖ ≤ a*J := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul ht' hz (norm_nonneg _) ha'.le
  have hR : Differentiable ℂ (parcialesZ D) := by unfold parcialesZ; fun_prop
  have hg' : (R*J)*ρ < 1 := by rwa [mul_assoc]
  have heq : coste (J*K) (J*ρ) R = coste K ρ (R*J) := by unfold coste; rw [mul_assoc,mul_assoc]
  unfold costeCentro
  rw [heq,← mul_div_mul_right a R hj.ne']
  refine propaga (mul_pos ha' hj) (mul_le_mul_of_nonneg_right hr.le hj.le)
    (hR.differentiableOn.sub hf) ?_ hd hw
  intro u he
  exact (norm_sub_le _ _).trans (add_le_add (torres h (mul_pos (ha'.trans hr) hj).le hg' f he.le) (hm u he))

def promedio (s : ℕ) (b a : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  media (Set.Icc b a) (nucleo s) (fun y => F ((y:ℂ)*z))

theorem uniforme (K ρ C : ℝ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hj : 0 < J) (hg : R*(J*ρ) < 1) (hm : 0 ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (D : Fin s → Fin s → ℝ), Clase D K ρ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ], Campos D μ →
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (closedBall 0 (R*J)) →
      (∀ u : ℂ, ‖u‖ = R*J → ‖F u‖ ≤ M) →
      DivisibleOrigen ⌊β*s⌋₊ (fun u => parcialesZ D u - F u) →
    ∀ z : ℂ, ‖z‖ ≤ J → ‖promedio s b a F z‖ ≤ Real.exp (C+1) →
      ‖polDisco D z - promedio s b a F z‖ * (2*Real.exp C) ≤ B*Real.exp (-(s/d)) := by
  obtain ⟨B,d,hB,hd,he⟩ := ReinasFisica.Ventana.uniforme (J*K) (J*ρ) C ha hb hb' hr hm
    (show 0 < 2/β by positivity)
  refine ⟨B,d,hB,hd,?_⟩
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/β)]
    with s hcost hsize
  have hq : (s:ℝ) ≤ 2/β * ⌊β*s⌋₊ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hβ]
    linarith only [(div_le_iff₀ hβ).mp hsize,Nat.lt_floor_add_one (β*s)]
  intro D h Ω _ μ _ f F hf hf' hgerm z hz hv
  have ha' := zero_lt_one.trans ha
  have hR := ha'.trans hr
  have hg' : a*(J*ρ) < 1 := by
    by_cases hρ : 0 ≤ J*ρ
    · exact (mul_le_mul_of_nonneg_right hr.le hρ).trans_lt hg
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha'.le (le_of_not_ge hρ)) zero_lt_one
  have hcont : ContinuousOn (fun u : ℂ => F (u*z)) (closedBall 0 R) := by
    refine hf.continuousOn.comp (show ContinuousOn (fun u : ℂ => u*z) _ by fun_prop) ?_
    intro u hu
    rw [mem_closedBall,dist_zero_right] at hu ⊢
    rw [norm_mul]
    exact mul_le_mul hu hz (norm_nonneg _) hR.le
  have hδ : 0 ≤ costeCentro s ⌊β*s⌋₊ (J*K) (J*ρ) a R M := by unfold costeCentro; positivity
  have hτ : 0 ≤ cola s a b := by unfold cola; positivity
  have hh' := ventanaEn (show MeasurableSet (intervalo s a b) from measurableSet_Icc)
    (intervaloPos h.tam ha') hδ (ReinasFisica.Ventana.integrablePeso h.tam ha' hcont hr.le)
    (aproximaEn h ha hr hj hg f hz hf hf' hgerm)
    (ReinasFisica.Ventana.normalizada h.tam ha' hb (fun y => F ((y:ℂ)*z))
      (ReinasFisica.Ventana.denominador h.tam hb (hb'.trans ha)))
    (colaEn ha hb hb' hj hg' h f hz) (colaMasa s ha hb hb')
  exact (mul_le_mul_of_nonneg_right (hh'.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hτ)))
    (by positivity : 0 ≤ 2*Real.exp C)).trans (hcost s _ (by omega) le_rfl hq)


open ReinasEtiquetas
open scoped Matrix.L2OpNorm

def tasaMedia (b a M R : ℝ) :=
  Momentos.constante b a * (Disco.cuadratico M R + Disco.lineal M R)

/-- El primer momento se toma con signo. No se integra su valor absoluto. -/
theorem desviacion (hs : 0 < s) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hsim : 1-b ≤ R-1) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ F (closedBall 0 R))
    (hm : ∀ u : ℂ, ‖u‖ = R → ‖F u‖ ≤ M) :
    ‖media (Set.Icc b a) (nucleo s) (fun y => F y) - F 1‖ ≤ tasaMedia b a M R / s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hr' := ha.trans hr
  obtain ⟨h₀,h₁,h₂⟩ := Momentos.integrables (a:=a) s hb
  have hc : ContinuousOn (fun y : ℝ => F y) (Set.Icc b a) := by
    refine hf.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_
    intro y hy
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hb.le.trans hy.1)]
    exact hy.2.trans hr.le
  obtain ⟨hj,_,h1,h2⟩ := Momentos.normalizados (k:=(s:ℂ)) hb hb' ha hs'
    (by simp) (by simp)
  obtain ⟨hp,ht⟩ := Disco.segundo hr' hf hm
  refine (ReinasFisica.Gamma.momentos (f:=fun y => F y) (A:=0)
    (B:=Disco.cuadratico M R) (p:=deriv F 1) measurableSet_Icc h₀ h₁ h₂
    ((Momentos.continua s hb).mul hc).integrableOn_Icc hj ?_).trans ?_
  · intro y hy
    rw [zero_add]
    exact ht y (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have hD := (Momentos.constantePos hb hb' ha).le
  have hQ : 0 ≤ Disco.cuadratico M R := by
    have h : 0 < R-1 := sub_pos.mpr hr'
    unfold Disco.cuadratico Disco.lineal
    positivity
  rw [mul_zero,zero_add,div_le_iff₀ (norm_pos_iff.mpr hj)]
  refine (add_le_add (mul_le_mul_of_nonneg_right h2 hQ)
    (mul_le_mul h1 hp (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold tasaMedia
  ring


/-- Ancla de la hoja. Sólo se exige la identidad de gérmenes, el
recuento de excesos del artículo y la clase física. No se pide una
estimación sobre la hoja ni sobre su integral. -/
theorem gammaDisco (K ρ : ℝ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hsim : 1-b ≤ R-1) (hj : 0 < J) (hg : R*(J*ρ) < 1)
    {β A : ℝ} (hβ : 0 < β) (hA : 1 ≤ A) (hc : 4 * Exceso.coste A * β ≤ 1) :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (D : Fin s → Fin s → ℝ), Clase D K ρ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ], Campos D μ →
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (closedBall 0 (R*J)) →
      DivisibleOrigen ⌊β*s⌋₊ (fun u => parcialesZ D u - F u) →
      (∀ z : ℂ, ‖z‖ ≤ R*J → Exceso.acopla s ⌊β*s⌋₊ A (raiz D z) (F z)) →
      GammaDisco D J E₀ := by
  let L := Real.exp (techo K (R*J) ρ)
  let M := 2*L
  let P := tasaMedia b a M R
  have hR := ha.trans hr
  have hR' : 0 < R := zero_lt_one.trans hR
  have hM : 0 < M := by unfold M L; positivity
  have hP : 0 ≤ P := by
    have hD := (Momentos.constantePos hb hb' ha).le
    have h : 0 < R-1 := sub_pos.mpr hR
    unfold P tasaMedia Disco.cuadratico Disco.lineal
    positivity
  let C := M+P
  have hC : 0 ≤ C := add_nonneg hM.le hP
  have hcost := Exceso.positivo hA
  obtain ⟨B,d,hB,hd,he⟩ := uniforme K ρ C ha hb hb' hr hj hg hM.le hβ
  refine ⟨B*d + P + M*Exceso.coste A, by positivity, ?_⟩
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (2*Exceso.coste A)] with s hu hlarge
  intro D h Ω _ μ _ f F hf hgerm hx
  have hs : (0:ℝ) < s := by exact_mod_cast h.tam
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast h.tam
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h.operador
  have hg' : (R*J)^2*ρ^2 < 1 := by
    rw [← mul_pow,mul_assoc]
    have hnn : 0 ≤ R*(J*ρ) := by positivity
    rw [pow_two]
    exact (mul_le_of_le_one_left hnn hg.le).trans_lt hg
  have hq : 4 * Exceso.coste A * ⌊β*s⌋₊ ≤ (s:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ β*s))
      (show 0 ≤ 4 * Exceso.coste A by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hs.le hc
  have htr (u : ℂ) (hu : ‖u‖ ≤ R*J) :=
    Exceso.errores hA h.tam hq hlarge (dosCotas h hg' hu).2 (hx u hu)
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hz' := hz.trans (le_mul_of_one_le_left hj.le hR.le)
  let U : ℂ → ℂ := fun u => F (u*z)
  have maps (u : ℂ) (hw : ‖u‖ ≤ R) : ‖u*z‖ ≤ R*J := by
    rw [norm_mul]
    exact mul_le_mul hw hz (norm_nonneg _) hR'.le
  have hu' : DifferentiableOn ℂ U (closedBall 0 R) := by
    refine hf.comp (show DifferentiableOn ℂ (fun u : ℂ => u*z) _ by fun_prop) ?_
    intro u hw
    rw [mem_closedBall,dist_zero_right] at hw ⊢
    exact maps u hw
  have herr : ‖promedio s b a F z - F z‖ ≤ P / s := by
    have e := desviacion h.tam ha hb hb' hr hsim hM.le hu'
      (fun u hw => (htr _ (maps u hw.le)).2)
    unfold promedio P
    simpa only [U,one_mul] using e
  have hav : ‖promedio s b a F z‖ ≤ Real.exp (C+1) := by
    refine (show ‖promedio s b a F z‖ ≤ ‖promedio s b a F z - F z‖ + ‖F z‖ from
      by simpa using norm_add_le (promedio s b a F z - F z) (F z)).trans ?_
    have e := add_le_add (herr.trans (div_le_self hP hs1)) (htr z hz').2
    refine e.trans ?_
    unfold C
    change P + M ≤ Real.exp (M+P+1)
    rw [add_comm P M]
    linarith only [Real.add_one_le_exp (M+P+1)]
  have hcmp := hu D h Ω μ f F hf (fun u hw => (htr _ hw.le).2) hgerm z hz hav
  have hex : Real.exp (-(s/d)) ≤ d/s := by
    rw [Real.exp_neg,← inv_div (s:ℝ) d]
    exact inv_anti₀ (show (0:ℝ) < s/d by positivity)
      (show (s:ℝ)/d ≤ Real.exp (s/d) by linarith only [Real.add_one_le_exp ((s:ℝ)/d)])
  have hub : ‖polDisco D z - promedio s b a F z‖ ≤ B*d/s := by
    have h1 : 1 ≤ 2*Real.exp C := by linarith only [Real.add_one_le_exp C,hC]
    rw [mul_div_assoc]
    exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans
      (hcmp.trans (mul_le_mul_of_nonneg_left hex hB.le))
  rw [add_div,add_div]
  have tri (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  exact (tri _ (F z) _).trans (add_le_add
    ((tri _ (promedio s b a F z) _).trans (add_le_add hub herr)) (htr z hz').1)

/-- En la escala de las hojas se usa X para el truncamiento y E para
el disco de la carta. El umbral es común a todo s ≥ c n. -/
theorem cartaHoja {lam : ℝ} (e : ReinasFibras.Hoja.Escala lam)
    {β A : ℝ} (hβ : 0 < β) (hA : 1 ≤ A) (hc : 4 * Exceso.coste A * β ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ),
      e.c * (n:ℝ) ≤ s → Clase D e.C e.ρ →
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (closedBall 0 e.X) →
      Comun.Germen ⌊β*s⌋₊ D F →
      (∀ z : ℂ, ‖z‖ ≤ e.X → Exceso.acopla s ⌊β*s⌋₊ A (raiz D z) (F z)) →
      ReinasFisica.Gamma.Carta (polDisco D) (logRaiz D) e.E (techo e.C e.E e.ρ) := by
  have hE : 0 < e.E := by linarith only [e.hr,e.hR,e.he]
  have hR := (one_lt_div hE).mpr e.hx
  have heq := div_mul_cancel₀ e.X hE.ne'
  have hg : (e.X/e.E)*(e.E*e.ρ) < 1 := by
    rw [← mul_assoc,heq]
    exact (mul_le_mul_of_nonneg_right e.hy.le e.hρ).trans_lt e.hg
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (lt_min (show (0:ℝ) < 1 by norm_num) (sub_pos.mpr hR))
  have hw := lt_min_iff.mp hδ'
  have ha : 1 < 1+δ := by linarith
  have hb : 0 < 1-δ := sub_pos.mpr hw.1
  have hb' : 1-δ < 1 := by linarith
  have hr : 1+δ < e.X/e.E := by linarith only [hw.2]
  have hsim : 1-(1-δ) ≤ e.X/e.E-1 := by linarith only [hw.2]
  obtain ⟨E₀,_,h⟩ := gammaDisco e.C e.ρ ha hb hb' hr hsim hE hg hβ hA hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop e.hc
  filter_upwards [ht.eventually_ge_atTop (N:ℝ),ReinasC2Filas.Hojas.carta e E₀] with n hn hca
  intro s D hs hd F hf hgerm hx
  obtain ⟨⟨Ω,m,μ,hμ,⟨f⟩⟩,hdiv⟩ := hgerm
  have haux : (N:ℝ) ≤ (s:ℝ) := hn.trans hs
  have hNs : N ≤ s := by exact_mod_cast haux
  have hp := @hN s hNs D hd Ω m μ hμ f F
  rw [heq] at hp
  exact hca D hs hd (hp hf hdiv hx)

end
end ReinasC2Fisica.Ancla
