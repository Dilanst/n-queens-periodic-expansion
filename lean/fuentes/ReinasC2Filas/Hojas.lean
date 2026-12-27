import ReinasC2Articulo

namespace ReinasC2Filas.Hojas

open Finset Filter Metric Topology ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasComponentes.Llegada ReinasDiscos.Ancla ReinasFibras.Hoja ReinasRamas.Capas
open ReinasOperador (Recorte costeIns insercionLocal)
open scoped Classical

noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2200

variable {lam E₀ A K : ℝ} {s n d J : ℕ} {D : Fin s → Fin s → ℝ}

/-- La expansión por emparejamientos parciales comienza por el vacío. -/
theorem origen (D : Fin s → Fin s → ℝ) : polDisco D 0 = 1 := by
  have he : (∅ : Finset (Fin s × Fin s)) ∈ parciales s := by
    simp [parciales,ejesLibres,Set.InjOn]
  unfold polDisco
  rw [sum_eq_single_of_mem ∅ he]
  · have h : (s.factorial : ℝ) ≠ 0 := by positivity
    simp [div_self h]
  intro S _ hn
  rw [zero_pow (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hn)),mul_zero]

/-- La cota Gamma del artículo en el disco mayor da la carta normalizada,
    con umbral común para todos los lados s ≥ c n. -/
theorem carta (a : Escala lam) (E₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ),
      a.c * (n:ℝ) ≤ s → Clase D a.C a.ρ → GammaDisco D a.E E₀ →
      ReinasFisica.Gamma.Carta (polDisco D) (logRaiz D) a.E (techo a.C a.E a.ρ) := by
  have hE : 0 < a.E := by linarith only [a.hr,a.hR,a.he]
  have hg : a.E^2 * a.ρ^2 < 1 := by
    have ht := (mul_le_mul_of_nonneg_right (a.hx.trans a.hy).le a.hρ).trans_lt a.hg
    rw [← mul_pow]
    nlinarith only [ht, mul_nonneg hE.le a.hρ]
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop a.hc
  filter_upwards [ht.eventually_ge_atTop (2*E₀*Real.exp (techo a.C a.E a.ρ))] with n hn
  intro s D hs h hΓ
  refine ⟨?_,?_,?_,?_⟩
  · intro z _
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun _ => ?_
    unfold polDisco
    fun_prop
  · intro z hz
    exact (logRaizAnalitico h hg).analyticAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  · intro z hz
    exact cotaLogRaiz h hg (mem_ball_zero_iff.mp hz).le
  intro z hz
  have hs' : 0 < (s:ℝ) := by exact_mod_cast h.tam
  refine (mul_le_mul_of_nonneg_right (hΓ z (ball_subset_closedBall hz))
    (Real.exp_pos _).le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hs']
  linarith only [hn.trans hs]

/-- La rama de la carta realiza el logaritmo del disco sin
    ambigüedad de múltiplos de 2πi en el germen. -/
theorem germen {R C : ℝ} (hR : 0 < R)
    (h : ReinasFisica.Gamma.Carta (polDisco D) (logRaiz D) R C) :
    ReinasFisica.Gamma.campo (polDisco D) (logRaiz D) =ᶠ[𝓝 (0:ℂ)]
      fun z => Complex.log (polDisco D z) := by
  let L := ReinasFisica.Gamma.campo (polDisco D) (logRaiz D)
  have h₀ : L 0 = 0 := by simp [L,ReinasFisica.Gamma.campo,origen,logRaiz]
  have hl : ContinuousAt L 0 :=
    (ReinasFisica.Gamma.analitica h 0 (mem_ball_self hR)).continuousAt
  have ht : ∀ᶠ z in 𝓝 (0:ℂ), ‖L z‖ < Real.pi :=
    hl.norm.eventually (gt_mem_nhds (by change ‖L 0‖ < Real.pi; rw [h₀,norm_zero]; exact Real.pi_pos))
  filter_upwards [ht,ball_mem_nhds (0:ℂ) hR] with z hz hz'
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (L z)).trans_lt hz)
  exact ((Complex.log_exp hi.1 hi.2.le).symm.trans
    (congrArg Complex.log (ReinasFisica.Gamma.recupera h hz')))

/-- Interpolación del error logarítmico después de separar su polinomio
    hasta el orden prescrito por la primera estimación local. -/
theorem tresDiscos (a : Escala lam) (hn : 0 < n) (hK : 0 ≤ K)
    {F G : ℂ → ℂ} (hf : DifferentiableOn ℂ F (closedBall 0 a.R))
    (hF : ∀ z ∈ closedBall (0:ℂ) a.R, ‖F z‖ ≤ K)
    (he : F =ᶠ[𝓝 (0:ℂ)] G) (hg : AnalyticAt ℂ G 0) (h₀ : G 0 = 0)
    (hc : ∑ i ∈ range (ordenInsercion J n), ‖coefGermen G i‖ * (2*a.r)^(i+1)
      ≤ K / (n:ℝ)^(J+1)) :
    ‖F 1‖ ≤ 3*K*pesoOrden n J lam := by
  let N := ordenInsercion J n
  let T := polError N (coefGermen G)
  have hT : Differentiable ℂ T := by unfold T polError; fun_prop
  have hp : ∀ z ∈ closedBall (0:ℂ) (2*a.r), ‖T z‖ ≤ K / (n:ℝ)^(J+1) := by
    intro z hz
    refine (norm_sum_le _ _).trans (le_trans ?_ hc)
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _) (norm_nonneg _)
  have ht : DivisibleOrigen (N+1) (fun z => F z - T z) := by
    refine ⟨_,regularCola hg (N+1),?_⟩
    filter_upwards [he] with z hz
    exact sub_eq_iff_eq_add'.mpr (hz.trans (separaGermen h₀ N z))
  have hi : closedBall (0:ℂ) (2*a.r) ⊆ closedBall 0 a.R := closedBall_subset_closedBall a.hR
  have hq : K / (n:ℝ)^(J+1) ≤ K :=
    div_le_self hK (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n from hn)))
  have hb (z) (hz : z ∈ closedBall (0:ℂ) (2*a.r)) : ‖F z - T z‖ ≤ 2*K := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hF z (hi hz)) ((hp z hz).trans hq))
  have hs (z) (hz : z ∈ closedBall (0:ℂ) a.r) :
      ‖F z‖ ≤ 3*K * (n:ℝ)^(-((J:ℝ)+1)) := by
    have hz' := mem_closedBall_zero_iff.mp hz
    have hc' := colaDisco a.hr ((hf.mono hi).sub hT.differentiableOn) hb ht hz'
    have hw := hp z (mem_closedBall_zero_iff.mpr (by linarith only [hz',a.hr]))
    rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)),
      show (J:ℝ)+1 = ((J+1:ℕ):ℝ) by simp,Real.rpow_natCast,← div_eq_mul_inv]
    have htail := hc'.trans (mul_le_mul_of_nonneg_left
      (colaAdmisible (J:=J) (d:=1) hn le_rfl) (by positivity))
    calc
      _ ≤ ‖F z - T z‖ + ‖T z‖ := by simpa using norm_add_le (F z - T z) (T z)
      _ ≤ _ := (add_le_add htail hw).trans_eq (by ring)
  have hr := a.hr
  have hR := a.hR
  have h₁ (z) (hz : z ∈ closedBall (0:ℂ) a.R) : ‖F z‖ ≤ 3*K :=
    (hF z hz).trans (by linarith)
  refine (tresRadios hr (by linarith) (by linarith) a.hl.le a.hl1 a.enlace hf hs h₁).trans_eq ?_
  have hk : 0 ≤ 3*K := by positivity
  rw [Real.mul_rpow hk (by positivity),← mul_assoc,← Real.rpow_add'
    hk (by linarith : (1:ℝ)-lam+lam ≠ 0),sub_add_cancel,Real.rpow_one,
    ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)),pesoOrden]
  congr 2
  ring

/-- Reserva para la conversión del error logarítmico a error relativo. -/
theorem reserva (a : Escala lam) (J : ℕ) : 12*tope a J + 4 ≤ caja (comun a J) := by
  have ht : 1 ≤ tope a J := (le_max_left _ _).trans (recorte a J)
  have hu : 0 ≤ tope a J := zero_le_one.trans ht
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold caja comun
  calc
    _ ≤ 2*tope a J + (3*(2*tope a J)*1 + 1)*(2*tope a J) := by nlinarith
    _ ≤ _ := by gcongr

/-- El error de la primera estimación local sobre la familia axial.
    La variable P ya tiene descontado el logaritmo de la hoja uniforme. -/
theorem logaritmo (a : Escala lam) (J : ℕ) (E₀ : ℝ) (hA : 0 ≤ A)
    (hAK : constanteRecorte a.c A J ≤ tope a J)
    (hK : techo a.C a.E a.ρ + 1 + a.W ≤ tope a J) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ),
    a.c * (n:ℝ) ≤ s → Clase D a.C a.ρ → GammaDisco D a.E E₀ →
    ∀ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) → P 0 = 0 →
    (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) →
    Recorte (ordenInsercion J n) J A s (fun i =>
      ‖coefGermen (desfase (polDisco D) P) i‖ * (2*a.r)^(i+1)) →
    ∃ l : ℂ, Complex.exp l = (Hhoja D:ℂ) ∧ ‖l - P 1‖ ≤ 3*tope a J*pesoOrden n J lam := by
  have hR : 0 < a.R := zero_lt_one.trans (radio a)
  have hE := hR.trans a.he
  have hi : closedBall (0:ℂ) a.R ⊆ ball 0 a.E := closedBall_subset_ball a.he
  have h₁ : (1:ℂ) ∈ ball 0 a.E := mem_ball_zero_iff.mpr (by
    rw [norm_one]; exact (radio a).trans a.he)
  filter_upwards [carta a E₀,umbralOrdenInsercion a.hc hA J,eventually_gt_atTop 0]
    with n hΓ ho hn
  intro s D hs h hD P hp hp₀ hw hc
  have hL := hΓ D hs h hD
  let L := ReinasFisica.Gamma.campo (polDisco D) (logRaiz D)
  have hl : DifferentiableOn ℂ L (closedBall 0 a.R) :=
    (ReinasFisica.Gamma.analitica hL).differentiableOn.mono hi
  have he : (fun z => L z - P z) =ᶠ[𝓝 (0:ℂ)] desfase (polDisco D) P := by
    filter_upwards [germen hE hL] with z hz
    simp only [L,hz,desfase,hp₀,sub_zero,origen,div_one]
  have hg : AnalyticAt ℂ (desfase (polDisco D) P) 0 :=
    ((hl.sub hp).analyticAt (closedBall_mem_nhds _ hR)).congr he
  have h₀ : desfase (polDisco D) P 0 = 0 := by simp [desfase,origen]
  have ht : 1 ≤ tope a J := (le_max_left _ _).trans hAK
  refine ⟨L 1,?_,tresDiscos a hn (zero_le_one.trans ht) (hl.sub hp) ?_ he hg h₀ ?_⟩
  · apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (logUnif s)).ne')
    rw [show Complex.exp (L 1) = polDisco D 1 from ReinasFisica.Gamma.recupera hL h₁,
      ← discoNormalizado h.tam,discoUno h.tam]
  · intro z hz
    exact (norm_sub_le _ _).trans ((add_le_add
      (ReinasFisica.Gamma.cota hL (hi hz)) (hw z hz)).trans hK)
  obtain ⟨hs',hN,hM⟩ := ho s hs
  have hm := insercionLocal hA hs' hN hM hc
  refine le_trans ?_ (hm.trans ?_)
  · exact sum_le_sum fun i _ => le_abs_self _
  have h₀' : 0 ≤ costeIns A J := by unfold costeIns; positivity
  have hb := a.hc
  apply (div_le_div_of_nonneg_left h₀' (by positivity)
    (pow_le_pow_left₀ (by positivity) hs (J+1))).trans
  rw [mul_pow,← div_div]
  exact div_le_div_of_nonneg_right ((le_max_right _ _).trans hAK) (by positivity)

/-- Al recuperar las escalas de filas, columnas y vacantes, se obtiene
    exactamente la condición de hoja de las ramas de activación. -/
theorem hoja (a : Escala lam) (J : ℕ) (E₀ : ℝ) (hA : 0 ≤ A)
    (hAK : constanteRecorte a.c A J ≤ tope a J)
    (hK : techo a.C a.E a.ρ + 1 + a.W ≤ tope a J)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Atomos} {w : Finset ℕ → ℝ} {L : Finset ℕ}
      (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ) (f g : Fin s → ℝ) (q V : ℝ),
    a.c * (n:ℝ) ≤ s → Clase D a.C a.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
    (∀ i j, H.entrada i j = f i * g j * D i j) →
    (∏ v ∈ H.V, w {v}) * ((∏ i, f i) * ∏ j, g j) = Real.exp q →
    GammaDisco D a.E E₀ →
    ∀ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) → P 0 = 0 →
    P 1 = ((V-q-logUnif s : ℝ):ℂ) →
    (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) →
    Recorte (ordenInsercion J n) J A s (fun i =>
      ‖coefGermen (desfase (polDisco D) P) i‖ * (2*a.r)^(i+1)) →
    ReinasRamas.Llegada.Corta a d n J U w L V := by
  filter_upwards [logaritmo a J E₀ hA hAK hK,ReinasRamas.Llegada.uniformeRelativa a hC hd,
    encogeAncla a.hl J (comun a J),eventually_gt_atTop 0] with n he hr hb hn
  intro s U w L H D f g q V hs h hf hj hfg hq hΓ P hp hp₀ hp₁ hw hc
  obtain ⟨l,hl,he'⟩ := he D hs h hΓ P hp hp₀ hw hc
  let u := V-q-logUnif s
  have hw' : -u ≤ a.W := by
    have hh := hw 1 (mem_closedBall_zero_iff.mpr (by rw [norm_one]; exact (radio a).le))
    rw [hp₁,Complex.norm_real,Real.norm_eq_abs] at hh
    exact (neg_le_abs _).trans hh
  refine ⟨s,H,D,f,g,q,hs,h,hf,hj,hfg,hq,hw',?_⟩
  have ht := hr D hs h hf hj u hw' J
  have hv := (ReinasSaldo.Torres.potencias a hn J).1
  have hpos : 0 ≤ pesoOrden n J lam := (by positivity : 0 ≤ 1/(n:ℝ)^(J+1)).trans hv
  have hbox := mul_le_mul_of_nonneg_right (reserva a J) hpos
  have hsmall : ‖l-P 1‖ ≤ 1 := by linarith only [he',hbox,hb,hpos]
  have hx := Complex.norm_exp_sub_one_le hsmall
  have hexp : Complex.exp (l - P 1) - 1 = ((Hhoja D * Real.exp (-u) - 1:ℝ):ℂ) := by
    rw [sub_eq_add_neg l,Complex.exp_add,hl,hp₁]
    simp only [u,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_one]
  rw [hexp,Complex.norm_real,Real.norm_eq_abs] at hx
  rw [abs_sub_comm] at ht
  have htri := abs_sub_le (corta D (largo d J n)*Real.exp (-u)) (Hhoja D*Real.exp (-u)) 1
  change 2*(|corta D (largo d J n)*Real.exp (-u)-1| + 1/(n:ℝ)^(J+1)) ≤ _
  linarith only [htri,ht,hx,he',hv,hbox]

section Activacion

open ReinasFisica.Implicita (localmente unico)

variable {m : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [FiniteDimensional ℂ X] {ε C₈ : ℝ}

omit [FiniteDimensional ℂ X] in
/-- Los dos bloques triangulares del lema de activación. Se emplean la
    norma suprema de cada bloque y la norma máxima del producto. -/
theorem bloques {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (G : X →L[ℂ] X) (B : Y →L[ℂ] X) (L : X × Y →L[ℂ] X × Y)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hG : ∀ x, ‖x‖ ≤ A * ‖G x‖) (hB : ‖B‖ ≤ 16)
    (ha : ∀ x, (L x).1 = G x.1 + B x.2)
    (ho : ∀ x, ‖(L x).2 - x.2‖ ≤ 32*ε*‖x‖)
    (h : 32*(1+17*A)*ε ≤ 1/2) :
    ∀ x, ‖x‖ ≤ 2*(1+17*A)*‖L x‖ := by
  intro x
  let M := ‖L x‖ + 32*ε*‖x‖
  have hm : ‖L x‖ ≤ M := le_add_of_nonneg_right (by positivity)
  have hm' : 0 ≤ M := (norm_nonneg _).trans hm
  have hy : ‖x.2‖ ≤ M := by
    have ht := norm_add_le (L x).2 (x.2 - (L x).2)
    rw [show (L x).2 + (x.2 - (L x).2) = x.2 by abel,norm_sub_rev] at ht
    refine ht.trans (add_le_add ?_ (ho x))
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hx : ‖x.1‖ ≤ A * (M + 16*M) := by
    refine (hG _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [show G x.1 = (L x).1 - B x.2 by rw [ha,add_sub_cancel_right]]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (show ‖(L x).1‖ ≤ ‖L x‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans hm
    exact ((B.le_of_opNorm_le hB) _).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have ht : ‖x‖ ≤ (1+17*A)*M := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨by linarith only [hx,hm'],by linarith only [hy,mul_nonneg hA hm']⟩
  unfold M at ht
  linarith only [ht,mul_le_mul_of_nonneg_right h (norm_nonneg x)]

/-- La inversa del jacobiano a desplazamiento nulo es holomorfa en
    todas las variables de activación. La estimación de bloques da H = 2 K. -/
theorem inversa (F : (Fin m → ℂ) × X → X) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ z ∈ ball (0:Fin m → ℂ) 8, AnalyticAt ℂ F (z,0))
    (h : ∀ z ∈ ball (0:Fin m → ℂ) 8, ∀ x, ‖x‖ ≤ H * ‖fderiv ℂ (fun y => F (z,y)) 0 x‖) :
    ∃ B : (Fin m → ℂ) → X →L[ℂ] X, AnalyticOnNhd ℂ B (ball 0 8) ∧
    ∀ z ∈ ball (0:Fin m → ℂ) 8, ‖B z‖ ≤ H ∧ Function.Injective (B z) ∧
      ∀ x, B z (fderiv ℂ (fun y => F (z,y)) 0 x) = x := by
  let I := ContinuousLinearMap.inr ℂ (Fin m → ℂ) X
  let J := fun z => (fderiv ℂ F (z,0)).comp I
  have he (z) (hz : z ∈ ball (0:Fin m → ℂ) 8) :
      fderiv ℂ (fun y => F (z,y)) 0 = J z := by
    have hi : HasFDerivAt (fun y : X => (z,y)) I 0 :=
      (hasFDerivAt_const (𝕜:=ℂ) z (0:X)).prodMk (hasFDerivAt_id (0:X))
    exact ((ha z hz).differentiableAt.hasFDerivAt.comp 0 hi).fderiv
  have hu (z) (hz : z ∈ ball (0:Fin m → ℂ) 8) : IsUnit (J z) := by
    have hin : Function.Injective (J z) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have hx' := h z hz x
      rw [he z hz,hx,norm_zero,mul_zero] at hx'
      exact norm_le_zero_iff.mp hx'
    let e := LinearEquiv.ofBijective (J z).toLinearMap
      ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩
    exact ⟨e.toContinuousLinearEquiv.toUnit,rfl⟩
  refine ⟨fun z => Ring.inverse (J z),?_,?_⟩
  · intro z hz
    have hp : AnalyticAt ℂ (fun y : Fin m → ℂ => (y,(0:X))) z :=
      analyticAt_id.prod analyticAt_const
    have hd : AnalyticAt ℂ (fun y => fderiv ℂ F (y,0)) z :=
      AnalyticAt.comp (f := fun y : Fin m → ℂ => (y,(0:X))) (x := z) (ha z hz).fderiv hp
    have ht : AnalyticAt ℂ J z := by
      let T := ContinuousLinearMap.compL ℂ X ((Fin m → ℂ) × X) X
      exact AnalyticAt.comp (f := fun y : Fin m → ℂ => (fderiv ℂ F (y,0),I)) (x := z)
        (T.analyticAt_bilinear (fderiv ℂ F (z,0),I)) (hd.prod analyticAt_const)
    exact AnalyticAt.comp (f := J) (x := z) (analyticAt_inverse (𝕜:=ℂ) (hu z hz).unit) ht
  intro z hz
  have hj (x : X) : J z (Ring.inverse (J z) x) = x :=
    congrArg (fun B : X →L[ℂ] X => B x) (Ring.mul_inverse_cancel _ (hu z hz))
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hH ?_,Function.LeftInverse.injective hj,?_⟩
  · intro x
    have ht := h z hz (Ring.inverse (J z) x)
    rw [he z hz,hj] at ht
    exact ht
  intro x
  rw [he z hz]
  exact congrArg (fun B : X →L[ℂ] X => B x) (Ring.inverse_mul_cancel _ (hu z hz))

omit [FiniteDimensional ℂ X] in
/-- Control del inverso en el equilibrio desplazado. -/
theorem desplazado {J₀ J₁ : X →L[ℂ] X} (hK : 0 < K)
    (hsmall : 64*K^2*C₈*ε < 1/2)
    (hJ : ∀ x, ‖x‖ ≤ 2*K*‖J₀ x‖)
    (hd : ‖J₁ - J₀‖ ≤ C₈*(32*K*ε)) :
    ∀ x, ‖x‖ ≤ 4*K*‖J₁ x‖ := by
  intro x
  have hr := (J₁-J₀).le_of_opNorm_le hd x
  rw [ContinuousLinearMap.sub_apply,norm_sub_rev] at hr
  have ht := norm_add_le (J₀ x - J₁ x) (J₁ x)
  rw [sub_add_cancel] at ht
  have ha := mul_le_mul_of_nonneg_left (ht.trans (add_le_add hr le_rfl))
    (by positivity : 0 ≤ 2*K)
  linarith only [hJ x,ha,mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg x)]

/-- El desplazamiento inicial del artículo puede alcanzar la mitad del radio.
    La contracción estricta mantiene cada imagen en la bola abierta. -/
theorem fijo {G : (Fin m → ℂ) × X → X} {z : Fin m → ℂ} {r q : ℝ}
    (hr : 0 < r) (hq : q < 1/2) (h₀ : ‖G (z,0)‖ ≤ r/2)
    (h : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖G (z,x) - G (z,y)‖ ≤ q * ‖x-y‖) :
    ∃ x, ‖x‖ < r ∧ G (z,x) = x := by
  let S := closedBall (0:X) r
  have hm (u : X) (hu : u ∈ S) : ‖G (z,u)‖ < r := by
    have hu' := mem_closedBall_zero_iff.mp hu
    have he := h u 0 hu' (by simpa using hr.le)
    rw [sub_zero] at he
    have ht := norm_add_le (G (z,u) - G (z,0)) (G (z,0))
    rw [sub_add_cancel] at ht
    by_cases h0 : u = 0
    · rw [h0]; linarith
    linarith only [he,ht,h₀,hu',mul_lt_mul_of_pos_right hq (norm_pos_iff.mpr h0)]
  let T := fun u => G (z,u)
  have hs : Set.MapsTo T S S :=
    fun u hu => mem_closedBall_zero_iff.mpr (hm u hu).le
  have hc : ContractingWith (1/2) (hs.restrict T S S) := by
    refine ⟨one_half_lt_one,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (G (z,u.val)) (G (z,v.val)) ≤ ((1/2 : NNReal) : ℝ) * dist u.val v.val
    simp only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact (h _ _ (mem_closedBall_zero_iff.mp u.property) (mem_closedBall_zero_iff.mp v.property)).trans
      (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _))
  obtain ⟨v,hv,hf,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete S from isClosed_closedBall.isComplete) hs hc
    (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have he : G (z,v) = v := hf
  exact ⟨v,by simpa only [he] using hm v hv,he⟩

/-- Equilibrio holomorfo para las activaciones conjuntas, con las
    constantes del lema de activación. F es el margen corregido, B la
    inversa de su derivada en cero. -/
theorem equilibrio (F : (Fin m → ℂ) × X → X)
    (hK : 0 < K) (hε : 0 < ε) (hC : 0 ≤ C₈)
    (hsmall : 64*K^2*C₈*ε < 1/2)
    (ha : ∀ z ∈ ball (0:Fin m → ℂ) 8, ∀ x : X, ‖x‖ ≤ 32*K*ε → AnalyticAt ℂ F (z,x))
    (h₀ : ∀ z ∈ ball (0:Fin m → ℂ) 8, ‖F (z,0)‖ ≤ 8*ε)
    (hJ : ∀ z ∈ ball (0:Fin m → ℂ) 8, ∀ x, ‖x‖ ≤ 2*K * ‖fderiv ℂ (fun y => F (z,y)) 0 x‖)
    (hd : ∀ z ∈ ball (0:Fin m → ℂ) 8, ∀ x : X, ‖x‖ ≤ 32*K*ε →
      ‖fderiv ℂ (fun y => F (z,y)) x - fderiv ℂ (fun y => F (z,y)) 0‖ ≤ C₈*‖x‖) :
    ∃ f : (Fin m → ℂ) → X, AnalyticOnNhd ℂ f (ball 0 8) ∧
      ∀ z ∈ ball (0:Fin m → ℂ) 8, ‖f z‖ < 32*K*ε ∧ F (z,f z) = 0 ∧
        ∀ x, ‖x‖ ≤ 32*K*ε → F (z,x) = 0 → x = f z := by
  obtain ⟨B,hb,hi⟩ := ReinasC2Filas.Hojas.inversa F (by positivity : 0 ≤ 2*K)
    (fun z hz => ha z hz 0 (by rw [norm_zero]; positivity)) hJ
  let G := fun p : (Fin m → ℂ) × X => p.2 - B p.1 (F p)
  let S := ball (0:Fin m → ℂ) 8
  let d := 32*K*ε
  let q := 64*K^2*C₈*ε
  have hr : 0 < d := by unfold d; positivity
  have hg (z) (hz : z ∈ S) (x : X) (hx : ‖x‖ ≤ d) : AnalyticAt ℂ G (z,x) := by
    have hp : AnalyticAt ℂ (fun p : (Fin m → ℂ) × X => B p.1) (z,x) :=
      (hb z hz).comp ((ContinuousLinearMap.fst ℂ (Fin m → ℂ) X).analyticAt (z,x))
    let T := (1 : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X))
    exact ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) X).analyticAt (z,x)).sub
      (AnalyticAt.comp (f := fun p : (Fin m → ℂ) × X => (B p.1,F p)) (x := (z,x))
        (T.analyticAt_bilinear (B z,F (z,x))) (hp.prod (ha z hz x hx)))
  have hm (z) (hz : z ∈ S) : ‖G (z,0)‖ ≤ d/2 := by
    change ‖(0:X) - B z (F (z,0))‖ ≤ d/2
    rw [zero_sub,norm_neg]
    exact ((B z).le_of_opNorm_le (hi z hz).1 _).trans
      ((mul_le_mul_of_nonneg_left (h₀ z hz) (by positivity : 0 ≤ 2*K)).trans_eq
        (by unfold d; ring))
  have hl (z) (hz : z ∈ S) (x y : X) (hx : ‖x‖ ≤ d) (hy : ‖y‖ ≤ d) :
      ‖G (z,x) - G (z,y)‖ ≤ q * ‖x - y‖ := by
    let P := fun u => F (z,u)
    have hf (u) (hu : u ∈ closedBall (0:X) d) : DifferentiableAt ℂ P u := by
      have hh : AnalyticAt ℂ (fun y : X => (z,y)) u := analyticAt_const.prod analyticAt_id
      exact ((ha z hz u (mem_closedBall_zero_iff.mp hu)).comp hh).differentiableAt
    have hd' (u) (hu : u ∈ closedBall (0:X) d) :
        ‖fderiv ℂ P u - fderiv ℂ P 0‖ ≤ C₈*d :=
      (hd z hz u (mem_closedBall_zero_iff.mp hu)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hC)
    have hres := (convex_closedBall (0:X) d).norm_image_sub_le_of_norm_fderiv_le'
      hf hd' (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    have he : G (z,x) - G (z,y) = -(B z (P x - P y - fderiv ℂ P 0 (x-y))) := by
      rw [map_sub,map_sub,show B z (fderiv ℂ P 0 (x-y)) = x-y from (hi z hz).2.2 _]
      change x - B z (P x) - (y - B z (P y)) = _
      abel
    rw [he,norm_neg]
    exact ((B z).le_of_opNorm_le (hi z hz).1 _).trans
      ((mul_le_mul_of_nonneg_left hres (by positivity : 0 ≤ 2*K)).trans_eq
        (by unfold d q; ring))
  have hcut (z) (hz : z ∈ S) : ReinasFisica.Implicita.Corta G z d := by
    intro x y hx hy
    exact (hl z hz x y hx hy).trans (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _))
  have hex (z : Fin m → ℂ) : ∃ x, z ∈ S → ‖x‖ < d ∧ G (z,x) = x := by
    by_cases hz : z ∈ S
    · obtain ⟨u,hu⟩ := fijo hr hsmall (hm z hz) (hl z hz)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using hex
  refine ⟨f,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,hg'⟩ := localmente (hg z hz _ (hf z hz).1.le) (hcut z hz)
      (hf z hz).1 (hf z hz).2
    apply hu.congr
    filter_upwards [isOpen_ball.mem_nhds hz,hg'] with y hy hy'
    exact unico (hcut y hy) hy'.1.le (hf y hy).1.le hy'.2 (hf y hy).2
  intro z hz
  obtain ⟨hx,he⟩ := hf z hz
  refine ⟨hx,?_,?_⟩
  · apply (hi z hz).2.1
    rw [map_zero]
    exact sub_eq_self.mp (show f z - B z (F (z,f z)) = f z from he)
  intro x hx' he'
  refine unico (hcut z hz) hx' hx.le ?_ he
  change x - B z (F (z,x)) = x
  rw [he',map_zero,sub_zero]

omit [FiniteDimensional ℂ X] in
/-- Activación de cualquier conjunto de filas por el mismo potencial Q,
    con la solución del sistema de margen escogida antes de Y.
    La cota de Q sólo se necesita sobre equilibrios en el círculo. -/
theorem activacion (F : (Fin m → ℂ) × X → X) (Q : (Fin m → ℂ) × X → ℂ)
    (f : (Fin m → ℂ) → X) {r W : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 8))
    (he : ∀ z ∈ ball (0:Fin m → ℂ) 8, ‖f z‖ < r ∧ F (z,f z) = 0 ∧
        ∀ x, ‖x‖ ≤ r → F (z,x) = 0 → x = f z)
    (hQ : ∀ z ∈ ball (0:Fin m → ℂ) 8, ∀ x, ‖x‖ < r → F (z,x) = 0 → AnalyticAt ℂ Q (z,x))
    (hW : ∀ (Y : Finset (Fin m)) (t : ℂ), ‖t‖ = 4 → ∀ x, ‖x‖ < r →
      F (rayo Y t,x) = 0 → ‖Q (rayo Y t,x)‖ ≤ W) :
    ∃ P : Finset (Fin m) → ℂ → ℂ,
      (∀ Y, ∀ x, ‖x‖ ≤ r → F (bandera Y,x) = 0 → P Y 1 = Q (bandera Y,x)) ∧
      (∀ Y, DifferentiableOn ℂ (P Y) (closedBall 0 4)) ∧
      (∀ Y, ∀ t : ℂ, ‖t‖ = 4 → ‖P Y t‖ ≤ W) ∧ GermenComun P := by
  let H := fun z => Q (z,f z)
  have ha : AnalyticOnNhd ℂ H (ball 0 8) := by
    intro z hz
    have hp : AnalyticAt ℂ (fun y => (y,f y)) z := analyticAt_id.prod (hf z hz)
    exact AnalyticAt.comp (f := fun y => (y,f y)) (x := z) (hQ z hz _ (he z hz).1 (he z hz).2.1) hp
  have hm (Y : Finset (Fin m)) (t : ℂ) (ht : ‖t‖ ≤ 4) :
      rayo Y t ∈ ball (0:Fin m → ℂ) 8 := by
    apply mem_ball_zero_iff.mpr
    refine ((rayo Y).le_of_opNorm_le (normaRayo Y) t).trans_lt ?_
    linarith only [ht]
  refine ⟨fun Y => H ∘ rayo Y,?_,?_,?_,H,ha _ (mem_ball_self (by norm_num)),?_⟩
  · intro Y x hx h0
    have hy : rayo Y 1 = bandera Y := by simp [rayo]
    have hs := hm Y 1 (by norm_num)
    rw [hy] at hs
    change H (rayo Y 1) = Q (bandera Y,x)
    rw [(he _ hs).2.2 x hx h0,hy]
  · intro Y t ht
    exact ((ha _ (hm Y t (mem_closedBall_zero_iff.mp ht))).comp
      ((rayo Y).analyticAt t)).differentiableAt.differentiableWithinAt
  · intro Y t ht
    have hu := he _ (hm Y t ht.le)
    exact hW Y t ht _ hu.1 hu.2.1
  intro Y
  exact Eventually.of_forall fun _ => rfl

/-- Uso en la máscara de llegada del artículo. La función Q lleva restado
    el logaritmo de la permanente del escalado de la máscara original.
    Se comprueban las identidades en el conjunto total y en las caras
    pequeñas únicamente en ceros del margen F. -/
theorem datos {t p : ℕ} {η ρ V C σ W : ℝ} (a : Escala lam)
    (π : ReinasEstabilidad.OrdenFila n) (z : ReinasEstabilidad.Posicion n)
    (hn : 0 < n) (hρ : ρ^2 ≤ 4/3) (hW : 0 ≤ W)
    (hw : 4 + 24*W ≤ caja (comun a J))
    (hK : 0 < K) (hε : 0 < ε) (hC : 0 ≤ C₈) (hsmall : 64*K^2*C₈*ε < 1/2)
    (h : ∀ (R G : Fin (n-t) → Fin n), ReinasTrayecto.numerados π t z R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (ReinasEmpareja.Precios.mascara π t z R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      ∃ (F : (Fin (n-t) → ℂ) × X → X) (Q : (Fin (n-t) → ℂ) × X → ℂ),
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x : X, ‖x‖ ≤ 32*K*ε → AnalyticAt ℂ F (y,x)) ∧
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ‖F (y,0)‖ ≤ 8*ε) ∧
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ ≤ 2*K * ‖fderiv ℂ (fun w => F (y,w)) 0 x‖) ∧
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x : X, ‖x‖ ≤ 32*K*ε →
        ‖fderiv ℂ (fun w => F (y,w)) x - fderiv ℂ (fun w => F (y,w)) 0‖ ≤ C₈*‖x‖) ∧
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < 32*K*ε → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (r : ℂ), ‖r‖ = 4 → ∀ x, ‖x‖ < 32*K*ε →
        F (rayo Y r,x) = 0 → ‖Q (rayo Y r,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < 32*K*ε → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < 32*K*ε → F (bandera Y,x) = 0 →
        ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = ReinasEmpareja.Campo.masa (ReinasEmpareja.Precios.mascara π t z R G)
          (ReinasEmpareja.Precios.original R G) Y ∧
        T L = c + (Q (bandera Y,x)).re ∧
        ReinasRamas.Llegada.Ramas a d n J p U w T L Y.card)) :
    ReinasC2Radios.Caras.Datos C σ a d J p η ρ π t z V := by
  intro R G hRG M u v hM
  obtain ⟨F,Q,ha,h₀,hJ,hd,hQ,hb,hfull,hfaces⟩ := h R G hRG M u v hM
  obtain ⟨f,hf,he⟩ := equilibrio F hK hε hC hsmall ha h₀ hJ hd
  obtain ⟨P,hP,hdP,hc,hg⟩ := activacion F Q f hf he hQ hb
  have hs (Y : Finset (Fin (n-t))) : bandera Y ∈ ball (0:Fin (n-t) → ℂ) 8 := by
    have ht := (rayo Y).le_of_opNorm_le (normaRayo Y) 1
    rw [show rayo Y 1 = bandera Y by simp [rayo],norm_one,one_mul] at ht
    exact mem_ball_zero_iff.mpr (by linarith only [ht])
  refine ⟨P,W*((n-t:ℕ):ℝ)^2,?_,hρ,by positivity,?_,hdP,hc,hg,?_⟩
  · obtain ⟨hr,hz,_⟩ := he _ (hs univ)
    rw [hP univ _ hr.le hz]
    exact hfull _ hr hz
  · have hm : ((n-t:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hW
    have hu := mul_le_mul_of_nonneg_right hw (sq_nonneg (n:ℝ))
    have hsq : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ hn' (by decide)
    linarith only [ht,hu,hm,hn',hsq]
  intro Y hy
  obtain ⟨hr,hz,_⟩ := he _ (hs Y)
  rw [hP Y _ hr.le hz]
  exact hfaces Y hy _ hr hz

end Activacion

end
end ReinasC2Filas.Hojas
