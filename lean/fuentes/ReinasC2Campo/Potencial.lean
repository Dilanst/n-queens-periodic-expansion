import ReinasC2Gamma.Carta

/-! Se retiene la ecuación compleja de los potenciales que intervienen
en la carta de los menores. Sus dos promedios permiten calcular la
primera variación sin diferenciar la inversa de Newton. -/
namespace ReinasC2Campo.Potencial
open Finset Filter Metric ReinasC2Gamma ReinasFisica ReinasFisica.Coordenadas
open ReinasFisica.Newton ReinasFisica.Fisico
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3400
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {C γ c δ B d ζ : ℝ} {a b : Campo s}

def Rama (M : Fin s → Fin s → ℝ) (a b : Campo s) (c : ℝ) : Prop :=
  (∀ i, a i 0 = 0) ∧ (∀ j, b j 0 = 0) ∧
  ∀ z ∈ ball (0 : E s) (c*s), J M ((fun i => a i z),(fun j => b j z)) =
    R M (z,((fun i => a i z),(fun j => b j z)))

def Ramificada {T : Finset (Sit s)} (P : Carta.Datos T M ζ B d) : Prop :=
  Rama M P.iz P.de P.c

/-- La selección de Fisico.construccion, conservando el origen y el
sistema que satisface la rama antes de restringirla a las prescripciones. -/
theorem construccion (hM : Datos M C γ) (hr : Radios C γ c δ) :
    ∃ a b : Campo s, Equilibrado M a b c δ ∧ Rama M a b c := by
  obtain ⟨f,ha,hf⟩ := rama hM hr
  have h0 : f 0 = 0 := by
    have hs := hM.pos
    have hc := hr.c0
    apply ((hf 0 (mem_ball_self (by positivity))).2.2 0 (by simpa using hr.d0.le) ?_).symm
    apply Prod.ext <;> funext i <;> simp [J,R,r,media]
  refine ⟨A f,D f,⟨?_,?_,?_,?_,?_⟩,fun i => by simp [A,h0],fun i => by simp [D,h0],
    fun z hz => (hf z hz).2.1⟩
  · intro i z hz
    have ht : AnalyticAt ℂ (fun y => (f y).1) z :=
      ((ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt (f z)).comp (ha z hz)
    exact analyticAt_pi_iff.mp ht i
  · exact fun i z hz => ((coords (f z)).1 i).trans (hf z hz).1.le
  · intro j z hz
    have ht : AnalyticAt ℂ (fun y => (f y).2) z :=
      ((ContinuousLinearMap.snd ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt (f z)).comp (ha z hz)
    exact analyticAt_pi_iff.mp ht j
  · exact fun j z hz => ((coords (f z)).2 j).trans (hf z hz).1.le
  intro U h hU
  obtain ⟨hu,hz⟩ := Vivos.corto hr.c1 le_rfl hU
  obtain ⟨hn,he,hu'⟩ := hf (borra U) hz
  obtain ⟨hr',hi'⟩ := real U hr.d0 hn he hu'
  obtain ⟨hl,hc⟩ := margenes hM h hu he
  have hm (i j : Fin (k U)) : (Vivos.matriz M (A f) (D f) h i j:ℂ) =
      (s:ℂ)/(k U:ℂ) * V M (f (borra U)) h i j := by
    simp only [Vivos.matriz,Vivos.ejeA,Vivos.ejeB,A,D,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,hr',hi',V,k,
      neg_add,neg_neg]
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast hM.pos.ne'
  have hk : (k U:ℂ) ≠ 0 := by
    exact_mod_cast (show k U ≠ 0 by unfold k; rw [vivos h]; omega)
  have hk' : (s:ℂ)/(k U:ℂ) * ((k U:ℂ)/s) = 1 := by field_simp
  constructor
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp only [hm,←mul_sum]
    exact (congrArg (fun z : ℂ => (s:ℂ)/(k U:ℂ) * z) (hl i)).trans hk'
  intro j
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [hm,←mul_sum]
  exact (congrArg (fun z : ℂ => (s:ℂ)/(k U:ℂ) * z) (hc j)).trans hk'




def proy (e : Sit s) : E s →L[ℂ] ℂ :=
  PiLp.proj (𝕜:=ℂ) 1 (fun _ : Sit s => ℂ) e

theorem resto (w : Fin s → ℝ) (φ : Sit s → Fin s) (u : Fin s → E s → ℂ)
    (hu : ∀ i, DifferentiableAt ℂ (u i) 0) (hz : ∀ i, u i 0 = 0) :
    HasFDerivAt (𝕜:=ℂ) (fun z : E s => r φ w z (fun i => u i z))
      (∑ e : Sit s, ((w (φ e) : ℂ) - (s : ℂ)⁻¹) • proy e) 0 := by
  have h (j : Fin s) : HasFDerivAt (𝕜:=ℂ)
      (fun z : E s => (w j : ℂ)*(1+u j z - Complex.exp (u j z))) 0 0 := by
    have hd := (hu j).hasFDerivAt
    simpa [hz] using (((hd.const_add 1).sub hd.cexp).const_mul (w j : ℂ))
  have h' (e : Sit s) : HasFDerivAt (𝕜:=ℂ) (fun z : E s => z e *
      ((w (φ e) : ℂ)*Complex.exp (u (φ e) z) - (s:ℂ)⁻¹))
      (((w (φ e) : ℂ) - (s:ℂ)⁻¹) • proy e) 0 := by
    have hp : HasFDerivAt (𝕜:=ℂ) (fun z : E s => z e) (proy e) 0 := (proy e).hasFDerivAt
    convert hp.mul
      ((((hu (φ e)).hasFDerivAt.cexp).const_mul (w (φ e):ℂ)).sub_const (s:ℂ)⁻¹) using 1
    apply ContinuousLinearMap.ext; intro x
    simp [hz]
  simpa only [r,sum_const_zero,zero_add] using
    (HasFDerivAt.sum (u:=univ) (fun j _ => h j)).add
      (HasFDerivAt.sum (u:=univ) (fun e _ => h' e))

theorem mediaR (hs : 0 < s) (w : Fin s → Fin s → ℝ) (hw : ∀ j, ∑ i, w i j = 1)
    (φ : Sit s → Fin s) (u : Fin s → Fin s → E s → ℂ)
    (hu : ∀ i j, DifferentiableAt ℂ (u i j) 0) (hz : ∀ i j, u i j 0 = 0) :
    HasFDerivAt (𝕜:=ℂ) (fun z : E s => ∑ i, r φ (w i) z (fun j => u i j z)) 0 0 := by
  have h := HasFDerivAt.sum (u:=univ) (fun i _ => resto (w i) φ (u i) (hu i) (hz i))
  have h' : (∑ i, ∑ e : Sit s, ((w i (φ e) : ℂ) - (s:ℂ)⁻¹) • proy e) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    rw [← sum_smul,sum_sub_distrib,← Complex.ofReal_sum,hw,Complex.ofReal_one,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0),sub_self,zero_smul]
  rw [h'] at h
  exact h

theorem sumaEje (hs : 0 < s) (hc : 0 < c) (w : Fin s → Fin s → ℝ)
    (hw : ∀ j, ∑ i, w i j = 1) (φ : Sit s → Fin s) (u : Fin s → Fin s → E s → ℂ)
    (hu : ∀ i j, DifferentiableAt ℂ (u i j) 0) (hz : ∀ i j, u i j 0 = 0)
    (a : Campo s) (he : ∀ z ∈ ball (0:E s) (c*s),
      2 * media (fun i => a i z) = media (fun i => r φ (w i) z (fun j => u i j z))) :
    HasFDerivAt (𝕜:=ℂ) (fun z : E s => ∑ i, a i z) 0 0 := by
  have h := (mediaR hs w hw φ u hu hz).const_mul ((2:ℂ)⁻¹)
  have h' : HasFDerivAt (𝕜:=ℂ)
      (fun z : E s => (2:ℂ)⁻¹ * ∑ i, r φ (w i) z (fun j => u i j z)) 0 0 := by
    convert h using 1
    apply ContinuousLinearMap.ext; intro x
    simp
  apply h'.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:E s) (show 0 < c*(s:ℝ) by positivity)] with z hzz
  have h₁ := he z hzz
  unfold media at h₁
  have h₂ : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  apply mul_left_cancel₀ (inv_ne_zero h₂)
  linear_combination (1/2:ℂ) * h₁

/-- Ambas sumas de potenciales tienen primera variación nula. -/
theorem cancelacion (hm : Datos M C γ) (hc : 0 < c)
    (he : Equilibrado M a b c δ) (hr : Rama M a b c) :
    HasFDerivAt (𝕜:=ℂ) (S a b) 0 0 := by
  have hs := hm.pos
  have ho : (0:E s) ∈ ball 0 (c*s) := mem_ball_self (by positivity)
  have hu (i j : Fin s) : DifferentiableAt ℂ (fun z => a i z + b j z) 0 :=
    (he.ha i _ ho).differentiableAt.add (he.hb j _ ho).differentiableAt
  have hz (i j : Fin s) : a i 0 + b j 0 = 0 := by rw [hr.1,hr.2.1,zero_add]
  have ha := sumaEje hs hc M hm.columnas Prod.snd (fun i j z => a i z + b j z) hu hz a
    (by
      intro z h
      rw [← doble hs M hm.columnas (fun i => a i z) (fun j => b j z)]
      exact congrArg (fun x : X s => media x.1) (hr.2.2 z h))
  have hb := sumaEje hs hc (fun j i => M i j) hm.filas Prod.fst
    (fun j i z => a i z + b j z) (fun j i => hu i j) (fun j i => hz i j) b (by
      intro z h
      rw [← doble hs (fun j i => M i j) hm.filas (fun j => b j z) (fun i => a i z)]
      exact congrArg (fun x : X s => media x.2) (hr.2.2 z h))
  have ht (e : Sit s) : HasFDerivAt (𝕜:=ℂ)
      (fun z : E s => z e * (a e.1 z + b e.2 z)) 0 0 := by
    have hp : HasFDerivAt (𝕜:=ℂ) (fun z : E s => z e) (proy e) 0 := (proy e).hasFDerivAt
    convert hp.mul (hu e.1 e.2).hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro x
    simp [hz]
  simpa only [S,sum_const_zero,zero_add,sub_zero] using
    (HasFDerivAt.sum (u:=univ) (fun e _ => ht e)).sub (ha.add hb)


/-- Cota de Cauchy para valores en el espacio de escalares o de formas
continuas. El radio r es la distancia reservada hasta el borde. -/
theorem cauchy {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E s → F} {r R N : ℝ} {x : E s} (hr : 0 < r) (hn : 0 ≤ N)
    (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ y ∈ ball (0:E s) R, ‖f y‖ ≤ N) (hx : ‖x‖+r ≤ R) :
    ‖fderiv ℂ f x‖ ≤ (2*N+1)/r := by
  refine ContinuousLinearMap.opNorm_le_bound' _ (by positivity) ?_
  intro v hv
  have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let l := fun z : ℂ => x + z • v
  have hl : ∀ z, HasDerivAt l v z := by
    intro z
    simpa [l] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have h0 : l 0 = x := by simp [l]
  have hd : 0 < r/‖v‖ := by positivity
  have hin (z : ℂ) (hz : z ∈ ball (0:ℂ) (r/‖v‖)) : l z ∈ ball (0:E s) R := by
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    exact lt_of_lt_of_le (add_lt_add_left
      ((lt_div_iff₀ hv').mp (mem_ball_zero_iff.mp hz)) _) hx
  have hder : DifferentiableOn ℂ (f ∘ l) (ball 0 (r/‖v‖)) :=
    fun z hz => ((ha _ (hin z hz)).differentiableAt.comp z (hl z).differentiableAt).differentiableWithinAt
  have hmap : Set.MapsTo (f ∘ l) (ball (0:ℂ) (r/‖v‖)) (ball ((f ∘ l) 0) (2*N+1)) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    simp only [Function.comp_apply]
    linarith only [hb _ (hin z hz),hb _ (hin 0 (mem_ball_self hd))]
  have hd0 := ((ha _ (hin 0 (mem_ball_self hd))).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (hl 0)).deriv
  rw [h0] at hd0
  rw [← hd0]
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball hder hmap hd).trans_eq (by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div])

variable {T : Finset (Sit s)} (P : Carta.Datos T M ζ B d)

def baseCarta (z : E s) : ℂ :=
  S P.iz P.de z + Gamma.campo P.H P.W z - Gamma.campo P.H P.W 0

theorem baseCero (h : Ramificada P) : baseCarta P 0 = 0 := by
  simp [baseCarta,S,h.1,h.2.1]

theorem baseAnalitica : AnalyticOnNhd ℂ (baseCarta P) (ball 0 (ζ*s)) := by
  intro z hz
  have hz' := ball_subset_ball (mul_le_mul_of_nonneg_right P.radio (Nat.cast_nonneg s)) hz
  exact (((Coordenadas.analitica P.escala.ha P.escala.hb) _ hz').add
    (Gamma.analitica P.carta _ hz')).sub analyticAt_const

theorem baseAcotada (hs : 0 < s) (hb : 0 ≤ B) {z : E s} (hz : z ∈ ball 0 (ζ*s)) :
    ‖baseCarta P z‖ ≤ (3*B)*s := by
  have hc := P.pos
  have hz' := ball_subset_ball (mul_le_mul_of_nonneg_right P.radio (Nat.cast_nonneg s)) hz
  have ht : ‖z‖ ≤ (s:ℝ) := (mem_ball_zero_iff.mp hz').le.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg s) P.uno)
  have hδ : 0 ≤ P.δ :=
    (norm_nonneg _).trans (P.escala.ca ⟨0,hs⟩ z hz')
  have h₁ := (Coordenadas.cota ht hδ (fun i => P.escala.ca i z hz')
    (fun j => P.escala.cb j z hz')).trans
    (mul_le_mul_of_nonneg_right P.campo (Nat.cast_nonneg s))
  have h₂ := (Gamma.cota P.carta hz').trans P.techo
  have h₃ := (Gamma.cota P.carta (mem_ball_self (by positivity))).trans P.techo
  have h₄ := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hs : (1:ℝ) ≤ s) hb
  unfold baseCarta
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  linarith only [h₄]


theorem basePrimera (hm : Datos M C γ) (h : Ramificada P) (hz : 0 < ζ) (hb : 0 ≤ B) :
    ‖fderiv ℂ (baseCarta P) 0‖ ≤ ((2*B+1)/ζ)/s := by
  have hs := hm.pos
  have hc := P.pos
  have h₁ := cancelacion hm hc P.escala h
  have h₂ := (Gamma.analitica P.carta 0 (mem_ball_self (by positivity))).differentiableAt.hasFDerivAt
  have h₃ : fderiv ℂ (baseCarta P) 0 = fderiv ℂ (Gamma.campo P.H P.W) 0 := by
    simpa only [baseCarta,zero_add] using
      ((h₁.add h₂).sub_const (Gamma.campo P.H P.W 0)).fderiv
  rw [h₃,div_div]
  exact cauchy (by positivity) hb (Gamma.analitica P.carta)
    (fun _ hy => (Gamma.cota P.carta hy).trans P.techo)
    (by rw [norm_zero,zero_add]; exact mul_le_mul_of_nonneg_right P.radio (Nat.cast_nonneg _))

def costeUno (ζ B : ℝ) := (6*B+1)/(ζ/3)
def costeDos (ζ B : ℝ) := (2*costeUno ζ B + 1)/(ζ/3)

/-- Se reservan dos radios iguales antes de aplicar dos veces Cauchy.
Las constantes dependen de la clase y no de la máscara. -/
theorem baseHessiana (hs : 0 < s) (hz : 0 < ζ) (hb : 0 ≤ B)
    {z : E s} (h : z ∈ ball 0 (ζ/3*s)) :
    ‖fderiv ℂ (fderiv ℂ (baseCarta P)) z‖ ≤ costeDos ζ B/s := by
  have hr : 0 < ζ/3*s := by positivity
  have ha := baseAnalitica P
  have hi : 2*(ζ/3*s) ≤ ζ*s := by linarith only [hr]
  have hd : AnalyticOnNhd ℂ (fderiv ℂ (baseCarta P)) (ball 0 (2*(ζ/3*s))) :=
    fun x hx => (ha _ (ball_subset_ball hi hx)).fderiv
  have ht (x : E s) (hx : x ∈ ball 0 (2*(ζ/3*s))) :
      ‖fderiv ℂ (baseCarta P) x‖ ≤ costeUno ζ B := by
    have hh : ‖x‖ + ζ/3*s ≤ ζ*s := by linarith only [mem_ball_zero_iff.mp hx]
    refine (cauchy hr (by positivity : 0 ≤ (3*B)*s) ha
      (fun _ hy => baseAcotada P hs hb hy) hh).trans ?_
    unfold costeUno
    rw [div_le_div_iff₀ hr (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hs : (1:ℝ) ≤ s) hz.le]
  have hx : ‖z‖+ζ/3*s ≤ 2*(ζ/3*s) := by linarith only [mem_ball_zero_iff.mp h]
  exact (cauchy hr (by unfold costeUno; positivity : 0 ≤ costeUno ζ B) hd ht hx).trans_eq (by
    unfold costeDos
    rw [div_div])


theorem baseCambio (hs : 0 < s) (hz : 0 < ζ) (hb : 0 ≤ B) {x y : E s}
    (hx : x ∈ ball 0 (ζ/3*s)) (hy : y ∈ ball 0 (ζ/3*s)) :
    ‖fderiv ℂ (baseCarta P) y - fderiv ℂ (baseCarta P) x‖ ≤ costeDos ζ B/s * ‖y-x‖ := by
  have hi : ζ/3*s ≤ ζ*s := by linarith only [show 0 < ζ*s by positivity]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz' => (baseAnalitica P z (ball_subset_ball hi hz')).fderiv.differentiableAt)
    (fun _ h => baseHessiana P hs hz hb h) (convex_ball 0 _) hx hy

theorem baseTaylor (hm : Datos M C γ) (h : Ramificada P) (hz : 0 < ζ) (hb : 0 ≤ B)
    {x : E s} (hx : x ∈ ball 0 (ζ/3*s)) :
    ‖baseCarta P x‖ ≤ (((2*B+1)/ζ)/s + costeDos ζ B/s * ‖x‖) * ‖x‖ := by
  have hs := hm.pos
  have h0 : (0:E s) ∈ ball 0 (ζ/3*s) := mem_ball_self (by positivity)
  have hi : ζ/3*s ≤ ζ*s := by linarith only [show 0 < ζ*s by positivity]
  have hle := mem_ball_zero_iff.mp hx
  have hd (z : E s) (hzz : z ∈ closedBall 0 ‖x‖) :
      ‖fderiv ℂ (baseCarta P) z‖ ≤ ((2*B+1)/ζ)/s + costeDos ζ B/s * ‖x‖ := by
    have h' := baseCambio P hs hz hb h0 (closedBall_subset_ball hle hzz)
    rw [sub_zero] at h'
    have h'' := norm_sub_le (fderiv ℂ (baseCarta P) 0) (fderiv ℂ (baseCarta P) 0 - fderiv ℂ (baseCarta P) z)
    rw [sub_sub_cancel,norm_sub_rev] at h''
    exact h''.trans (add_le_add (basePrimera P hm h hz hb)
      (h'.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hzz)
        (by unfold costeDos costeUno; positivity))))
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz' => (baseAnalitica P z (ball_subset_ball hi (closedBall_subset_ball hle hz'))).differentiableAt)
    hd (convex_closedBall 0 _) (mem_closedBall_self (norm_nonneg x))
    (show x ∈ closedBall 0 ‖x‖ from mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [baseCero P h,sub_zero] using hr

open ReinasRetorno ReinasRecorte

/-- Coste factorial del borrado, incluyendo el signo inferior.
Se suman logaritmos de razones consecutivas bajo un único techo. -/
theorem ajuste (hs : 0 < s) {k : ℕ} (hk : 2*k ≤ s) :
    |Real.log (Cociente.razon s (s-k))| ≤ (2/(s:ℝ)*k)*k := by
  induction k with
  | zero =>
    simp [Cociente.razon,show (s.factorial:ℝ) ≠ 0 by positivity]
  | succ k ih =>
    have hm : 0 < s-k := by omega
    have hq : 0 < (s:ℝ) / ↑(s-k) := by positivity
    have hr : 0 < Cociente.razon s (s-k) := by unfold Cociente.razon; positivity
    have hu : 1 ≤ (s:ℝ) / ↑(s-k) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast Nat.sub_le s k
    have hv : (s:ℝ) / ↑(s-k) - 1 ≤ 2/s*k := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),Nat.cast_sub (by omega : k ≤ s)]
      have ht : 2*(k:ℝ) ≤ s := by exact_mod_cast (show 2*k ≤ s by omega)
      field_simp
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) k)]
    have ht : (s-k).factorial = (s-k) * (s-(k+1)).factorial := by
      simpa only [show s - (k+1) + 1 = s-k by omega] using Nat.factorial_succ (s-(k+1))
    have recu : Cociente.razon s (s-(k+1)) = (s:ℝ)/↑(s-k)*Cociente.razon s (s-k) := by
      unfold Cociente.razon
      rw [show s-(s-(k+1)) = k+1 by omega,show s-(s-k) = k by omega,pow_succ,ht,Nat.cast_mul]
      field_simp
      ring
    have hl : |Real.log ((s:ℝ)/↑(s-k))| ≤ 2/s*k := by
      rw [abs_of_nonneg (Real.log_nonneg hu)]
      exact (Real.log_le_sub_one_of_pos hq).trans hv
    rw [recu,Real.log_mul hq.ne' hr.ne',Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add hl (ih (by omega))).trans ?_)
    nlinarith only [show 0 ≤ 2/(s:ℝ)*k by positivity,show 0 ≤ 2/(s:ℝ) by positivity]

/-- Estimación cuadrática de la misma carta sobre vectores de borrado. -/
theorem valorCorto (hm : Datos M C γ) (h : Ramificada P) (hz : 0 < ζ) (hb : 0 ≤ B)
    {U : Finset (Sit s)} (hu : (U.card:ℝ) < ζ/3*s) :
    |Carta.valor P U| ≤ (((2*B+1)/ζ)/s + (costeDos ζ B+2)/s*U.card)*U.card := by
  have hs := hm.pos
  have hx := tam U
  have h₁ := baseTaylor P hm h hz hb (mem_ball_zero_iff.mpr (hx.trans_lt hu))
  have hv : 2*U.card ≤ s := by
    have hi := mul_le_mul_of_nonneg_right (P.radio.trans P.uno) (Nat.cast_nonneg s)
    have h₀ : (0:ℝ) ≤ U.card := by positivity
    exact_mod_cast (show 2*(U.card:ℝ) ≤ s by linarith only [hu,hi,h₀])
  have h₂ : |Menores.ajuste s U| ≤ (2/(s:ℝ)*U.card)*U.card := ajuste hs hv
  change |(baseCarta P (borra U)).re + Menores.ajuste s U| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add ((Complex.abs_re_le_norm _).trans h₁) h₂).trans ?_)
  have hp : 0 ≤ costeDos ζ B/s := by unfold costeDos costeUno; positivity
  have h₃ := mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left hx hp) (((2*B+1)/ζ)/s))
    hx (norm_nonneg _) (by positivity)
  exact (add_le_add_right h₃ _).trans_eq (by ring)


open ReinasInserta
open ReinasC2Paso.Campo (Escalar t mismaCarta)

def interpola (x : Sit s → ℝ) : ℝ :=
  ∑ U : Finset (Sit s) with 8*U.card ≤ s, diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, x i

theorem interpolaBorrado (U : Finset (Sit s)) (hu : 8*U.card ≤ s) :
    interpola (t U) = Menores.ajuste s U := by
  let q := fun V : Finset (Sit s) => diferenciaActiva (Menores.ajuste s) V * ∏ i ∈ V, t U i
  have hs : U.powerset ⊆ univ.filter (fun V : Finset (Sit s) => 8*V.card ≤ s) := by
    intro V hv
    exact mem_filter.mpr ⟨mem_univ _,(Nat.mul_le_mul_left 8 (card_le_card (mem_powerset.mp hv))).trans hu⟩
  have hq : ∑ V ∈ U.powerset, q V = interpola (t U) := by
    apply sum_subset hs
    intro V _ hv
    have hn : ¬ V ⊆ U := fun h => hv (mem_powerset.mpr h)
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
    have hz : ∏ j ∈ V, t U j = 0 := prod_eq_zero hi (by simp [t,hi'])
    simp only [q,hz,mul_zero]
  rw [← hq,← invierteActiva (Menores.ajuste s) U]
  refine sum_congr rfl fun V hv => ?_
  have hp : ∏ i ∈ V, t U i = 1 :=
    prod_eq_one fun i hi => by simp [t,mem_powerset.mp hv hi]
  simp only [q,hp,mul_one]

def complejo (x : Sit s → ℝ) : E s :=
  (WithLp.equiv 1 (Sit s → ℂ)).symm (fun i => (x i:ℂ))

theorem complejoBorrado (U : Finset (Sit s)) : complejo (t U) = borra U := by
  apply (WithLp.equiv 1 (Sit s → ℂ)).injective
  funext i
  exact mismaCarta U i

def eleva (μ : ReinasC2Paso.Campo.Vector s) : Escalar s :=
  fun Y => (baseCarta P (complejo (fun i => μ i Y))).re + interpola (fun i => μ i Y)

theorem restituye (U : Finset (Sit s)) (hu : 8*U.card ≤ s) :
    eleva P (fun i _ => t U i) ∅ = Carta.valor P U := by
  unfold eleva
  rw [complejoBorrado,interpolaBorrado U hu]
  rfl

theorem nulo (s : ℕ) : Menores.ajuste s (∅ : Finset (Sit s)) = 0 := by
  simp [Menores.ajuste,Cociente.razon,show (s.factorial:ℝ) ≠ 0 by positivity]

theorem atomoNulo (e : Sit s) : Menores.ajuste s {e} = 0 := by
  have hs := e.1.isLt
  have h : s.factorial = s * (s-1).factorial := by
    simpa only [show s-1+1 = s by omega] using Nat.factorial_succ (s-1)
  have hs' : 0 < s := by omega
  simp only [Menores.ajuste,card_singleton,Cociente.razon,h,Nat.cast_mul,
    show s-(s-1) = 1 by omega,pow_one]
  rw [div_self (by positivity),Real.log_one]


theorem bajo {U : Finset (Sit s)} (hu : U.card ≤ 1) : Menores.ajuste s U = 0 := by
  rcases eq_or_lt_of_le hu with h|h
  · obtain ⟨e,rfl⟩ := card_eq_one.mp h
    exact atomoNulo e
  rw [card_eq_zero.mp (by omega : U.card = 0)]
  exact nulo s

theorem diferenciaBaja {U : Finset (Sit s)} (hu : U.card ≤ 1) :
    diferenciaActiva (Menores.ajuste s) U = 0 := by
  refine sum_eq_zero fun V hv => ?_
  rw [bajo ((card_le_card (mem_powerset.mp hv)).trans hu),mul_zero]

theorem diferenciaDos {U : Finset (Sit s)} (hu : U.card = 2) :
    diferenciaActiva (Menores.ajuste s) U = Menores.ajuste s U := by
  unfold diferenciaActiva
  rw [sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
  · simp
  intro V hv hn
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hv,hn⟩)
  rw [bajo (by omega : V.card ≤ 1),mul_zero]

theorem coeficiente {U : Finset (Sit s)} (hu : 8*U.card ≤ s) {L : ℝ} (hl : 1 ≤ L)
    (hr : ReinasTerna.Borrado.radio 4 ≤ L) :
    |diferenciaActiva (Menores.ajuste s) U| ≤
      4 * (U.card.factorial:ℝ) * (L/s)^(U.card-1) := by
  have hp := zero_lt_one.trans_le hl
  by_cases h₁ : U.card ≤ 1
  · rw [diferenciaBaja h₁,abs_zero]
    positivity
  by_cases h₂ : U.card = 2
  · have hs : 0 < s := by omega
    rw [diferenciaDos h₂]
    refine (ajuste hs (by omega : 2*U.card ≤ s)).trans ?_
    rw [h₂]
    norm_num [Nat.factorial]
    field_simp
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
    linarith only [hl]
  exact Menores.factorial (by omega) (by exact_mod_cast hu) hr

open ReinasUnion.Norma ReinasCierreDos

/-- Efecto del factorial en cada grado de la norma de diferencias. -/
theorem pagoGrado (A : Finset (Sit s)) (p k : ℕ) (μ : ReinasC2Paso.Campo.Vector s)
    (hk : 8*k ≤ s) {L : ℝ} (hl : 1 ≤ L) (hr : ReinasTerna.Borrado.radio 4 ≤ L) :
    precio A Prod.fst p (fun Y =>
      ∑ U ∈ powersetCard k (univ : Finset (Sit s)),
        diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, μ i Y) ≤
      4 * (k.factorial:ℝ) * (L/s)^(k-1) *
        ∑ U ∈ powersetCard k (univ : Finset (Sit s)), ∏ i ∈ U, precio A Prod.fst p (μ i) := by
  refine (Centrado.lineal A Prod.fst p _
    (fun U Y => diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, μ i Y)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U hu => ?_
  have hc := (mem_powersetCard.mp hu).2
  rw [ReinasC2Paso.Derivada.homogenea A Prod.fst p _ (fun Y => ∏ i ∈ U, μ i Y)]
  have h := coeficiente (U:=U) (by rwa [hc]) hl hr
  rw [hc] at h
  exact mul_le_mul h (Media.acumulado A Prod.fst p μ U) (pago _ _ _ _)
    ((abs_nonneg _).trans h)


/-- Al marcar uno de los k+1 sitios y retirarlo, la suma restante
está mayorada por la de todos los subconjuntos de tamaño k. -/
theorem simetrica {ι : Type} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    (k.factorial : ℝ) * (∑ U ∈ powersetCard k (univ : Finset ι), ∏ i ∈ U, v i) ≤
      (∑ i, v i)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let L := powersetCard (k+1) (univ : Finset ι)
    let J := powersetCard k (univ : Finset ι)
    let q := fun U : Finset ι => ∏ i ∈ U, v i
    have hq (U) : 0 ≤ q U := prod_nonneg fun i _ => hv i
    have h₁ (i : ι) :
        (∑ U ∈ L with i ∈ U, q U) ≤ v i * ∑ V ∈ J, q V := by
      let H := L.filter (fun U => i ∈ U)
      have hsub : H.image (fun U => U.erase i) ⊆ J := by
        intro V hV
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hV
        obtain ⟨hu,hi⟩ := mem_filter.mp hU
        exact mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_erase_of_mem hi,(mem_powersetCard.mp hu).2,Nat.add_sub_cancel]⟩
      have hinj : Set.InjOn (fun U : Finset ι => U.erase i) (H : Set (Finset ι)) := by
        intro U hU V hV h
        simpa only [insert_erase (mem_filter.mp hU).2,insert_erase (mem_filter.mp hV).2]
          using congrArg (fun W : Finset ι => insert i W) h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun V _ _ => hq V)) (hv i))
      rw [sum_image hinj,mul_sum]
      exact le_of_eq (sum_congr rfl (fun U hU => (mul_prod_erase U v (mem_filter.mp hU).2).symm))
    have h₂ : ((k:ℝ)+1) * (∑ U ∈ L, q U) = ∑ i, ∑ U ∈ L with i ∈ U, q U := by
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [← sum_filter,show (univ.filter (fun i => i ∈ U)) = U by ext; simp,
        sum_const,nsmul_eq_mul,(mem_powersetCard.mp hU).2,Nat.cast_succ]
    have h₃ := sum_le_sum (s:=univ) (fun i _ => h₁ i)
    rw [← h₂,← sum_mul] at h₃
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    change ((k:ℝ)+1) * (k.factorial:ℝ) * (∑ U ∈ L, q U) ≤ _
    calc
      _ = k.factorial * (((k:ℝ)+1) * ∑ U ∈ L, q U) := by ring
      _ ≤ k.factorial * ((∑ i, v i) * ∑ V ∈ J, q V) :=
        mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)
      _ = (k.factorial * (∑ V ∈ J, q V)) * ∑ i, v i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sum_nonneg fun i _ => hv i)

theorem pagoPotencia (A : Finset (Sit s)) (p k : ℕ) (μ : ReinasC2Paso.Campo.Vector s)
    (hk : 8*k ≤ s) {L : ℝ} (hl : 1 ≤ L) (hr : ReinasTerna.Borrado.radio 4 ≤ L) :
    precio A Prod.fst p (fun Y =>
      ∑ U ∈ powersetCard k (univ : Finset (Sit s)),
        diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, μ i Y) ≤
      4 * (L/s)^(k-1) * (ReinasC2Paso.Campo.volumen A p μ)^k := by
  have hp := zero_lt_one.trans_le hl
  refine (pagoGrado A p k μ hk hl hr).trans ?_
  have hi := simetrica (fun i => precio A Prod.fst p (μ i)) (fun _ => pago _ _ _ _) k
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 4 * (L/s)^(k-1)))


def grados (s : ℕ) := (range (s+1)).filter (fun k => 8*(k+2) ≤ s)

theorem porGrados (x : Sit s → ℝ) :
    interpola x = ∑ k ∈ grados s,
      ∑ U ∈ powersetCard (k+2) (univ : Finset (Sit s)),
        diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, x i := by
  let I := univ.filter (fun U : Finset (Sit s) => 8*U.card ≤ s)
  let H := I.filter (fun U => 2 ≤ U.card)
  let g := fun U : Finset (Sit s) => U.card-2
  let q := fun U : Finset (Sit s) => diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, x i
  have h : ∑ U ∈ H, q U = interpola x := by
    apply sum_subset (filter_subset _ I)
    intro U hu hU
    have hi : U.card ≤ 1 := by
      have : ¬ 2 ≤ U.card := fun h => hU (mem_filter.mpr ⟨hu,h⟩)
      omega
    simp [q,diferenciaBaja hi]
  have hg : ∀ U ∈ H, g U ∈ grados s := by
    intro U hu
    simp only [H,I,mem_filter,mem_univ,true_and] at hu
    simp only [grados,g,mem_filter,mem_range]
    omega
  rw [← h,← sum_fiberwise_of_maps_to hg q]
  refine sum_congr rfl fun k hk => ?_
  have ht := (mem_filter.mp hk).2
  have he : H.filter (fun U => g U = k) = powersetCard (k+2) (univ : Finset (Sit s)) := by
    ext U
    simp only [H,I,g,mem_powersetCard,mem_filter,mem_univ,subset_univ,true_and]
    omega
  rw [he]

/-- Estimación del ajuste factorial sobre las caras, sin dependencia
del número de sitios de la máscara ni del orden p de la trayectoria. -/
theorem pagoInterpola (A : Finset (Sit s)) (p : ℕ) (μ : ReinasC2Paso.Campo.Vector s)
    {L : ℝ} (hl : 1 ≤ L) (hr : ReinasTerna.Borrado.radio 4 ≤ L)
    (hμ : L/s * ReinasC2Paso.Campo.volumen A p μ ≤ 1/2) :
    precio A Prod.fst p (fun Y => interpola (fun i => μ i Y)) ≤
      8 * (L/s) * ReinasC2Paso.Campo.volumen A p μ ^ 2 := by
  let v := ReinasC2Paso.Campo.volumen A p μ
  have hv : 0 ≤ v := sum_nonneg fun _ _ => pago _ _ _ _
  have hp := zero_lt_one.trans_le hl
  let f := fun (k : ℕ) (Y : Finset (Sit s)) =>
    ∑ U ∈ powersetCard (k+2) (univ : Finset (Sit s)),
      diferenciaActiva (Menores.ajuste s) U * ∏ i ∈ U, μ i Y
  have h₁ (k : ℕ) (hk : k ∈ grados s) :
      precio A Prod.fst p (f k) ≤ 4 * (L/s) * v^2 * (1/2:ℝ)^k := by
    refine (pagoPotencia A p (k+2) μ (mem_filter.mp hk).2 hl hr).trans ?_
    have ht : L/s*v ≤ 1/2 := hμ
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht k)
      (by positivity : 0 ≤ 4 * (L/s) * v^2))
    change 4 * (L/s)^(k+2-1) * v^(k+2) ≤ _
    rw [show k+2-1 = k+1 by omega,pow_succ,pow_add,mul_pow]
    exact le_of_eq (by ring)
  have h₂ : (∑ k ∈ grados s, (1/2:ℝ)^k) ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ (fun k _ => by positivity)).trans_eq tsum_geometric_two
  simp_rw [porGrados]
  refine (Centrado.lineal A Prod.fst p (grados s) f).trans ((sum_le_sum h₁).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*(L/s)*v^2)).trans_eq (by
    change _ = 8 * (L/s) * v^2
    ring)

end
end ReinasC2Campo.Potencial


