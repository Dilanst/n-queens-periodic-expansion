import ReinasUnica
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace ReinasComponentes
open Finset MeasureTheory ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000

variable {s : ℕ}

namespace Llegada

/-- Emparejamientos parciales del cuadrado entero. Al centrar, incluso
    las casillas prohibidas tienen una contribución. -/
def parciales (s : ℕ) : Finset (Finset (Fin s × Fin s)) :=
  (univ : Finset (Fin s × Fin s)).powerset.filter ejesLibres

def centrada (D : Fin s → Fin s → ℝ) (e : Fin s × Fin s) : ℝ :=
  D e.1 e.2 - (s:ℝ)⁻¹

def polTorres (D : Fin s → Fin s → ℝ) (y : ℝ) : ℝ :=
  ∑ U ∈ parciales s, y^U.card * ∏ e ∈ U, centrada D e

theorem cabeParcial {U : Finset (Fin s × Fin s)} (h : U ∈ parciales s) :
    U.card ≤ s := by
  have hx := card_image_of_injOn (mem_filter.mp h).2.1
  have hy := card_le_univ (U.image Prod.fst)
  rw [hx,Fintype.card_fin] at hy
  exact hy

theorem cuentaProlongaciones (U : Finset (Fin s × Fin s)) :
    masaPrescrita (fun _ _ : Fin s => 1) U =
      if ejesLibres U then ((s-U.card).factorial:ℝ) else 0 := by
  by_cases h : ejesLibres U
  · rw [if_pos h,masaConMenor _ h]
    simp [perHoja,menor,Fintype.card_perm,card_image_of_injOn h.1]
  · rw [if_neg h,imposiblePerm _ h]

theorem pesoGrafo (hs : 0 < s) (D : Fin s → Fin s → ℝ) (σ : Equiv.Perm (Fin s)) :
    (∏ e ∈ (univ : Finset (Fin s × Fin s)).filter (fun e => σ e.1 = e.2),
      (1 + (s:ℝ) * centrada D e)) = (s:ℝ)^s * ∏ i, D i (σ i) := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  calc
    _ = ∏ i, ((s:ℝ) * D i (σ i)) := by
      symm
      refine prod_bij (fun i _ => (i,σ i)) ?_ ?_ ?_ ?_
      · intro i _
        exact mem_filter.mpr ⟨mem_univ _,rfl⟩
      · intro i _ j _ he
        exact congrArg Prod.fst he
      · rintro ⟨i,j⟩ h
        exact ⟨i,mem_univ _,Prod.ext rfl (mem_filter.mp h).2⟩
      · intro i _
        simp only [centrada,mul_sub,mul_inv_cancel₀ hn]
        ring
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- Expansión exacta, con el factor de las prolongaciones. El producto
    de las entradas centradas puede tener ambos signos. -/
theorem expansionHoja (hs : 0 < s) (D : Fin s → Fin s → ℝ) :
    Hhoja D = ∑ U ∈ parciales s,
      ((s:ℝ)^U.card * ∏ e ∈ U, centrada D e) * (s-U.card).factorial / s.factorial := by
  let g (V : Finset (Fin s × Fin s)) := ∏ e ∈ V, (1 + (s:ℝ) * centrada D e)
  have hg (U : Finset (Fin s × Fin s)) :
      diferenciaActiva g U = (s:ℝ)^U.card * ∏ e ∈ U, centrada D e := by
    have h := extraeZeta g (fun T => ∏ e ∈ T, ((s:ℝ) * centrada D e))
      (fun V => prod_one_add V) U
    rwa [prod_mul_distrib,prod_const] at h
  have he := activaDesdeMenores (fun _ _ : Fin s => 1) univ g
  simp only [prod_const_one,one_mul,g,pesoGrafo hs] at he
  unfold Hhoja perHoja
  rw [mul_sum,he,sum_div,parciales,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  rw [hg,cuentaProlongaciones]
  by_cases h : ejesLibres U
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,mul_zero,zero_div]

def densidad (s : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * t^s / s.factorial

/-- Momentos inversos, incluida la integrabilidad del último término
    del polinomio. No se evalúa el cociente en el extremo cero. -/
theorem momento {j : ℕ} (hj : j ≤ s) (a : ℝ) :
    IntegrableOn (fun t : ℝ => densidad s t * (((s:ℝ)/t)^j * a)) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, densidad s t * (((s:ℝ)/t)^j * a)) =
      ((s:ℝ)^j * a) * (s-j).factorial / s.factorial := by
  have hp : 0 < ((s-j:ℕ):ℝ) + 1 := by positivity
  have hi := Real.GammaIntegral_convergent hp
  have he := (Real.Gamma_eq_integral hp).symm
  simp only [add_sub_cancel_right,Real.rpow_natCast] at hi he
  rw [Real.Gamma_nat_eq_factorial] at he
  have h : Set.EqOn (fun t : ℝ => densidad s t * (((s:ℝ)/t)^j * a))
      (fun t : ℝ => (Real.exp (-t) * t^(s-j)) * ((s:ℝ)^j * a / s.factorial))
      (Set.Ioi 0) := by
    intro t ht
    have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have htj : t^s = t^(s-j) * t^j := by rw [← pow_add,Nat.sub_add_cancel hj]
    dsimp only [densidad]
    rw [htj,div_pow]
    field_simp
    ring
  constructor
  · apply IntegrableOn.congr_fun _ h.symm measurableSet_Ioi
    exact Integrable.mul_const hi _
  · rw [setIntegral_congr_fun measurableSet_Ioi h,integral_mul_const,he]
    ring

theorem integrablePol (D : Fin s → Fin s → ℝ) :
    IntegrableOn (fun t : ℝ => densidad s t * polTorres D (s/t)) (Set.Ioi 0) := by
  simp only [polTorres,mul_sum]
  exact integrable_finset_sum (parciales s)
    (f:=fun U t => densidad s t * (((s:ℝ)/t)^U.card * ∏ e ∈ U, centrada D e))
    (fun U hU => (momento (cabeParcial hU) _).1)

/-- Identidad gamma para la permanente normalizada de cualquier matriz
    real de lado positivo. No exige doble estocasticidad ni soporte lleno. -/
theorem identidadGamma (hs : 0 < s) (D : Fin s → Fin s → ℝ) :
    Hhoja D = ∫ t : ℝ in Set.Ioi 0, densidad s t * polTorres D (s/t) := by
  rw [expansionHoja hs]
  simp only [polTorres,mul_sum]
  rw [integral_finset_sum (parciales s)
    (f:=fun U t => densidad s t * (((s:ℝ)/t)^U.card * ∏ e ∈ U, centrada D e))
    (fun U hU => (momento (cabeParcial hU) _).1)]
  exact sum_congr rfl fun U hU => (momento (cabeParcial hU) _).2.symm

open Metric Filter Topology

/-- Deformación axial de U a D, sin el factor de normalización. -/
def perDisco (D : Fin s → Fin s → ℝ) (z : ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin s), ∏ i, ((s:ℂ)⁻¹ + z * (centrada D (i,σ i):ℂ))

def polDisco (D : Fin s → Fin s → ℝ) (z : ℂ) : ℂ :=
  ∑ U ∈ parciales s, ((((s:ℝ)^U.card * ∏ e ∈ U, centrada D e) *
    (s-U.card).factorial / s.factorial : ℝ) : ℂ) * z^U.card

def integrando (D : Fin s → Fin s → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ U ∈ parciales s, ((densidad s t * (((s:ℝ)/t)^U.card *
    ∏ e ∈ U, centrada D e) : ℝ) : ℂ) * z^U.card

theorem integrableDisco (D : Fin s → Fin s → ℝ) (z : ℂ) :
    IntegrableOn (integrando D z) (Set.Ioi 0) := by
  unfold integrando
  refine integrable_finset_sum (parciales s)
    (f:=fun U t => ((densidad s t * (((s:ℝ)/t)^U.card *
      ∏ e ∈ U, centrada D e) : ℝ) : ℂ) * z^U.card) ?_
  intro U hU
  exact (Integrable.ofReal (𝕜:=ℂ) (momento (cabeParcial hU) _).1).mul_const _

theorem polEnGamma (D : Fin s → Fin s → ℝ) (z : ℂ) :
    polDisco D z = ∫ t : ℝ in Set.Ioi 0, integrando D z t := by
  unfold polDisco integrando
  rw [integral_finset_sum (parciales s)
    (f:=fun U t => ((densidad s t * (((s:ℝ)/t)^U.card *
      ∏ e ∈ U, centrada D e) : ℝ) : ℂ) * z^U.card)
    (fun U hU => (Integrable.ofReal (𝕜:=ℂ) (momento (cabeParcial hU) _).1).mul_const _)]
  refine sum_congr rfl fun U hU => ?_
  rw [integral_mul_const,integral_complex_ofReal,(momento (cabeParcial hU) _).2]

theorem discoReal (hs : 0 < s) (D : Fin s → Fin s → ℝ) (x : ℝ) :
    perDisco D x = (Real.exp (logUnif s):ℂ) * polDisco D x := by
  let Y : Fin s → Fin s → ℝ := fun i j => (s:ℝ)⁻¹ + x * centrada D (i,j)
  have hp : perDisco D x = (perHoja Y:ℂ) := by
    unfold perDisco perHoja Y
    push_cast
    rfl
  have he := normalizaHoja hs Y 0
  rw [Real.exp_zero,one_mul,zero_add] at he
  rw [hp,he,expansionHoja hs,Complex.ofReal_mul,Complex.ofReal_sum]
  apply congrArg ((Real.exp (logUnif s):ℂ) * ·)
  refine sum_congr rfl fun U _ => ?_
  have h (e : Fin s × Fin s) : centrada Y e = x * centrada D e := by
    simp [centrada,Y]
  simp_rw [h]
  rw [prod_mul_distrib,prod_const]
  push_cast
  ring

theorem perDiferenciable (D : Fin s → Fin s → ℝ) : Differentiable ℂ (perDisco D) := by
  unfold perDisco
  fun_prop

theorem discoNormalizado (hs : 0 < s) (D : Fin s → Fin s → ℝ) (z : ℂ) :
    perDisco D z = (Real.exp (logUnif s):ℂ) * polDisco D z := by
  have hf : AnalyticOnNhd ℂ (perDisco D) Set.univ := by
    intro x _
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall (perDiferenciable D))
  have hg : AnalyticOnNhd ℂ (fun w => (Real.exp (logUnif s):ℂ) * polDisco D w) Set.univ := by
    intro x _
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun _ => ?_
    unfold polDisco
    fun_prop
  refine hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_univ
    (Set.mem_univ (0:ℂ)) ?_ (Set.mem_univ z)
  refine Metric.mem_closure_iff.mpr fun ε hε => ⟨((ε/2:ℝ):ℂ),⟨discoReal hs D _,?_⟩,?_⟩
  · exact fun h => (show (ε/2:ℝ) ≠ 0 by positivity)
      (Complex.ofReal_eq_zero.mp (Set.mem_singleton_iff.mp h))
  · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith

/-- Identidad compleja en todo el plano, sin hipótesis espectral. -/
theorem gammaCompleja (hs : 0 < s) (D : Fin s → Fin s → ℝ) (z : ℂ) :
    perDisco D z = (Real.exp (logUnif s):ℂ) * ∫ t : ℝ in Set.Ioi 0, integrando D z t := by
  rw [discoNormalizado hs,polEnGamma]

theorem discoUno (hs : 0 < s) (D : Fin s → Fin s → ℝ) :
    perDisco D 1 = (Real.exp (logUnif s):ℂ) * (Hhoja D:ℂ) := by
  rw [discoNormalizado hs,expansionHoja hs,Complex.ofReal_sum]
  simp only [polDisco,one_pow,mul_one]

open Complex.HadamardThreeLines

/-- Interpolación con los radios r, 1 y R. El exponente l es
    log R / log (R/r) y se puede fijar antes de J. -/
theorem tresRadios {f : ℂ → ℂ} {r R l A B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (he : Real.log R = l * (Real.log R - Real.log r))
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (ha : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ A)
    (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ B) :
    ‖f 1‖ ≤ B^(1-l) * A^l := by
  let g : ℂ → ℂ := fun z => Complex.exp ((Real.log R:ℂ) -
    z * ((Real.log R:ℂ) - (Real.log r:ℂ)))
  have hg (z : ℂ) : ‖g z‖ = Real.exp (Real.log R - z.re * (Real.log R - Real.log r)) := by
    simp [g,Complex.norm_exp,Complex.mul_re]
  have hu (z : ℂ) (hz : 0 ≤ z.re) : g z ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right,hg]
    refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log hR).le
    exact sub_le_self _ (mul_nonneg hz (sub_nonneg.mpr (Real.log_le_log hr hle)))
  have hmap : Set.MapsTo g (verticalClosedStrip 0 1) (closedBall (0:ℂ) R) :=
    fun z hz => hu z hz.1
  have hd : DiffContOnCl ℂ (f ∘ g) (verticalStrip 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo zero_ne_one]
    have hdg : Differentiable ℂ g := by unfold g; fun_prop
    exact hf.comp hdg.differentiableOn hmap
  have hbound : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip 0 1) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hb _ (hmap hz)
  have hm : (l:ℂ) ∈ verticalClosedStrip 0 1 := ⟨hl,hl'⟩
  have hsmall (z : ℂ) (hz : z.re = 1) : ‖(f ∘ g) z‖ ≤ A := by
    apply ha
    rw [mem_closedBall,dist_zero_right,hg,hz,one_mul,sub_sub_cancel,Real.exp_log hr]
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' (f ∘ g) (a:=B) (b:=A)
    hm hd hbound (fun z hz => hb _ (hu z (show z.re = 0 from hz).ge))
    (fun z hz => hsmall z hz)
  have he' : (Real.log R:ℂ) - (l:ℂ) * ((Real.log R:ℂ) - (Real.log r:ℂ)) = 0 := by
    exact_mod_cast sub_eq_zero.mpr he
  simpa only [Function.comp_apply,g,he',Complex.exp_zero,Complex.ofReal_re] using hi

variable {r R lam B b A : ℝ} {n J : ℕ}

/-- Una sola suma en el disco inicial. Se reutiliza la extracción
    local con la partición constante uno como factor restante. -/
theorem discoInicial {Z P T : ℂ → ℂ} {δ : ℝ} {N : ℕ}
    (hr : 0 < r) (hB : 0 ≤ B) (hd : δ ≤ 1)
    (hN : (1/2:ℝ)^(N+1) ≤ δ)
    (hz : Differentiable ℂ Z)
    (hp : DifferentiableOn ℂ P (closedBall 0 (2*r)))
    (hc : ∀ z ∈ closedBall (0:ℂ) (2*r), ‖Z z * Complex.exp (-(P z))‖ ≤ B)
    (he : ErrorLocal Z P T r δ N) {z : ℂ} (h : ‖z‖ ≤ r) :
    ‖Z z * Complex.exp (-(P z)) - 1‖ ≤ (3*B*Real.exp 2+1)*δ := by
  have hδ : 0 ≤ δ := le_trans (by positivity) hN
  let F : Unit → ℂ → ℂ := fun _ w => Z w * Complex.exp (-(P w))
  have h0 : ErrorLocal (fun _ => 1) (fun _ => 0) (fun _ => 0) r δ N := by
    refine ⟨differentiableOn_const 0,fun _ _ => by simpa using hδ,
      fun _ => 0,differentiableAt_const _,Eventually.of_forall fun _ => ?_⟩
    simp
  have hD : DatosDisco {()} F r B δ N := by
    refine ⟨hr,hδ,fun _ _ => hz.differentiableOn.mul hp.neg.cexp,
      (fun w hw => by simpa [F] using hc w hw),fun _ => Z,Z,fun _ _ => 1,P,
      fun _ _ => 0,T,fun _ _ => 0,Eventually.of_forall fun _ => by simp,
      hp.differentiableAt (closedBall_mem_nhds _ (by positivity)),he,?_⟩
    exact fun _ _ => ⟨hz _,Eventually.of_forall fun _ => by simp [F],h0⟩
  simpa only [F,sum_singleton] using discoCorto hD hB hd hN h

/-- Basta una mayoración del polinomio integrado en el disco y
    una cota inferior para la parte real del potencial normalizado. -/
def Mayorante (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ) (R B : ℝ) : Prop :=
  ∃ M W : ℝ, M * Real.exp W ≤ B ∧
    ∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W ∧
      (∫ t : ℝ in Set.Ioi 0, ‖integrando D z t‖) ≤ M

theorem cotaDisco {D : Fin s → Fin s → ℝ} {P : ℂ → ℂ}
    (hs : 0 < s) (hb : Mayorante D P R B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖perDisco D z * Complex.exp (-(P z))‖ ≤ B := by
  obtain ⟨M,W,hw,h⟩ := hb
  intro z hz
  obtain ⟨he,hm⟩ := h z hz
  have hi : ‖∫ t : ℝ in Set.Ioi 0, integrando D z t‖ ≤ M :=
    (norm_integral_le_integral_norm _).trans hm
  rw [gammaCompleja hs,Complex.ofReal_exp,mul_comm (Complex.exp _),mul_assoc,
    ← Complex.exp_add,norm_mul,Complex.norm_exp,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,← sub_eq_add_neg]
  exact (mul_le_mul hi (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    ((norm_nonneg _).trans hi)).trans hw

/-- Para el ancla de torres basta controlar el error multiplicativo.
    No se elige logaritmo de la permanente en ningún disco. -/
theorem alcanzaUno {Z P : ℂ → ℂ} {δ : ℝ} {N : ℕ}
    (hn : 0 < n) (hB : 1 ≤ B) (hr : 0 < r) (hR : 2*r ≤ R)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (he : Real.log R = lam*(Real.log R - Real.log r))
    (hz : Differentiable ℂ Z)
    (hp : DifferentiableOn ℂ P (closedBall 0 R))
    (hc : ∀ z ∈ closedBall (0:ℂ) R, ‖Z z * Complex.exp (-(P z))‖ ≤ B)
    (hd : δ ≤ 1) (hN : (1/2:ℝ)^(N+1) ≤ δ) (hδ : δ ≤ B/(n:ℝ)^(J+1))
    (hT : ∃ T, ErrorLocal Z P T r δ N) :
    ‖Z 1 * Complex.exp (-(P 1)) - 1‖ ≤ caja B * pesoOrden n J lam := by
  obtain ⟨T,hT⟩ := hT
  have hB' := zero_le_one.trans hB
  have hcaja := caja_pos hB'
  have hm : closedBall (0:ℂ) (2*r) ⊆ closedBall 0 R := closedBall_subset_closedBall hR
  let f (z : ℂ) := Z z * Complex.exp (-(P z)) - 1
  have h₁ (z) (hz' : z ∈ closedBall (0:ℂ) R) : ‖f z‖ ≤ caja B := by
    refine (norm_sub_le _ _).trans (add_le_add (hc _ hz') ?_)
    rw [norm_one]
    exact one_le_mul_of_one_le_of_one_le (by exact le_add_of_nonneg_left (by positivity)) hB
  have h₀ (z) (hz' : z ∈ closedBall (0:ℂ) r) :
      ‖f z‖ ≤ caja B * (n:ℝ)^(-((J:ℝ)+1)) := by
    refine (discoInicial hr hB' hd hN hz (hp.mono hm) (fun w hw => hc w (hm hw))
      hT (z:=z) (by simpa using hz')).trans ?_
    rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)),
      show (J:ℝ)+1 = ((J+1:ℕ):ℝ) by simp,Real.rpow_natCast,← div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 3*B*Real.exp 2+1)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hB') (by positivity)
  have hf : DifferentiableOn ℂ f (closedBall 0 R) :=
    (hz.differentiableOn.mul hp.neg.cexp).sub (differentiableOn_const 1)
  refine (tresRadios hr (by linarith) (by linarith) hl hl' he hf h₀ h₁).trans_eq ?_
  rw [Real.mul_rpow hcaja (by positivity),← mul_assoc,← Real.rpow_add'
    hcaja (by linarith : (1:ℝ)-lam+lam ≠ 0),sub_add_cancel,Real.rpow_one,
    ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)),pesoOrden]
  congr 2
  ring

theorem errorPermanente {D : Fin s → Fin s → ℝ} {P : ℂ → ℂ} {g : ℝ}
    (hs : 0 < s) (hp : P 1 = ((logUnif s + g : ℝ):ℂ)) :
    ‖perDisco D 1 * Complex.exp (-(P 1)) - 1‖ =
      |Hhoja D * Real.exp (-g) - 1| := by
  rw [discoUno hs,hp,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    mul_comm (Real.exp (logUnif s)),mul_assoc,← Real.exp_add,
    show logUnif s + -(logUnif s + g) = -g by ring]

/-- Umbral común a todos los tamaños de menor, escalas y máscaras.
    Los radios y la tasa se fijan antes de J. -/
theorem anclaDisco (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b)
    (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ) (B g : ℝ),
      0 < s → constanteRecorte b (baseCoste A) J ≤ B →
      DifferentiableOn ℂ P (closedBall 0 R) → P 1 = ((logUnif s + g : ℝ):ℂ) →
      Mayorante D P R B → Apertura (perDisco D) P r b A J n →
      |Hhoja D * Real.exp (-g) - 1| ≤ caja B * pesoOrden n J lam := by
  let d := constanteRecorte b (baseCoste A) J
  have hd : 1 ≤ d := le_max_left _ _
  filter_upwards [realizaRecorte hb (baseCoste_nn hA) J,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop d]
    with n hrec hn hd'
  intro s D P B g hs hB hp hg hm ha
  have hp' := analiticaDisco hr (hp.mono (closedBall_subset_closedBall hR))
  have hz := perDiferenciable D
  have hz' : AnalyticAt ℂ (perDisco D) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hz)
  have hloc := hrec _ _ r hr hp'.differentiableAt (aperturaRecorta hA hz' hp' ha)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hδ : d / (n:ℝ)^(J+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hd'.trans (le_self_pow₀ hn' (by omega)))
  rw [← errorPermanente (D:=D) hs hg]
  exact alcanzaUno hn (hd.trans hB) hr hR hl hl' he hz hp (cotaDisco hs hm) hδ
    (colaAdmisible hn hd) (div_le_div_of_nonneg_right hB (by positivity)) hloc


open ReinasTrayecto ReinasMascara ReinasEstabilidad ReinasExistencia ReinasPaso

/-- Parámetros de la continuación con exponente fijo para todo J. -/
theorem tasaDisco (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    0 < Real.log R / Real.log (R/r) ∧ Real.log R / Real.log (R/r) ≤ 1 ∧
    Real.log R = Real.log R / Real.log (R/r) * (Real.log R - Real.log r) := by
  have hl : 0 < Real.log R := Real.log_pos hR
  have hm : Real.log r < 0 := Real.log_neg hr hr'
  have h : 0 < Real.log R - Real.log r := by linarith
  rw [Real.log_div (zero_lt_one.trans hR).ne' hr.ne']
  exact ⟨div_pos hl h,(div_le_one h).mpr (by linarith),(div_mul_cancel₀ _ h.ne').symm⟩

theorem encogeAncla (hl : 0 < lam) (J : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, caja B * pesoOrden n J lam ≤ 1/2 := by
  have h : Tendsto (fun n : ℕ => pesoOrden n J lam) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < lam*((J:ℝ)+1) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h' := h.const_mul (caja B)
  rw [mul_zero] at h'
  exact h'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

/-- La matriz de la hoja se puede anular en cualquier subconjunto.
    Se pide la apertura del potencial y una cota integral, nunca
    un error relativo, una permanente positiva o una tasa en el extremo. -/
def Ancla {U : Finset (Finset ℕ)} {L : Finset ℕ} {w : Finset ℕ → ℝ}
    (H : PlanoTorres s U L w) (V r R b A B : ℝ) (J n : ℕ) : Prop :=
  ∃ (D : Fin s → Fin s → ℝ) (a c : Fin s → ℝ) (q : ℝ) (P : ℂ → ℂ),
    (∀ i j, H.entrada i j = a i * c j * D i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, c j) = Real.exp q ∧
    DifferentiableOn ℂ P (closedBall 0 R) ∧ P 1 = ((V-q:ℝ):ℂ) ∧
    Mayorante D P R B ∧ Apertura (perDisco D) P r b A J n

theorem equilibraDisco (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hA : 0 ≤ A)
    (hB : constanteRecorte b (baseCoste A) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w) (V : ℝ), 0 < s →
      Ancla H V r R b A B J n → Equilibra H V (caja (2*B)*pesoOrden n J lam) := by
  filter_upwards [anclaDisco hr hR hl.le hl' he hb hA J,encogeAncla hl J B]
    with n hn hsml
  intro s U L w H V hs hh
  obtain ⟨D,a,c,q,P,hD,hq,hp,hp1,hm,ha⟩ := hh
  let g := V-q-logUnif s
  have hq' : logUnif s + g = V-q := by unfold g; ring
  have hγ := hn D P B g hs hB hp (by rw [hq',hp1]) hm ha
  refine ⟨D,a,c,q,g,_,hD,hq,hγ,hsml,?_⟩
  rw [show q + logUnif s + g - V = 0 by unfold g; ring,abs_zero,zero_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold ReinasInserta.pesoOrden; positivity)
  unfold caja
  linarith only [show 0 ≤ B^2 * Real.exp 2 by positivity]

/-- Aplicación a todas las hojas de un bosque sobre las líneas vivas.
    La constante se amplía una vez y no depende de la rama. -/
theorem controlaSoloTorres (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hA : 0 ≤ A)
    (hB : constanteRecorte b (baseCoste A) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℕ} {π : OrdenFila n} {z : Posicion n}
      {U : Finset (Finset ℕ)} {D : Finset ℕ} {w : Finset ℕ → ℝ}
      {Y T : Finset (Fin n)} {V : ℝ} (ht : t ≤ n) (hz : ParcialLegal π t z)
      (hy : Y.card < n-t) (hu : Tipos Y U w (vivas π t z))
      (ha : Alcance U w (vivas π t z) Y D T) (hs : SoloTorres U w D)
      (hv : ∀ v ∈ vivas π t z, 2*n ≤ v → {v} ∈ U),
      Ancla (Classical.choice (planoDeHoja ht hz hy hu ha hs hv).2) V r R b A B J n →
      ControlHoja U w D V (caja (2*B)*pesoOrden n J lam) := by
  filter_upwards [equilibraDisco hr hR hl hl' he hb hA hB] with n hn
  intro t π z U D w Y T V ht hz hy hu ha hs hv h
  exact llegadaEnHoja ht hz hy hu ha hs hv
    (hn _ V (planoDeHoja ht hz hy hu ha hs hv).1 h)


/-- El catálogo de la deformación contiene los pares completos. Se
    recupera el soporte usando el peso en el origen, aun si en el extremo
    se anulan casillas enteras. Las cubiertas de masa nula se conservan. -/
theorem particionAxial {U : Finset (Finset ℕ)} {L : Finset ℕ} {v : Finset ℕ → ℝ}
    {x : Finset ℕ → ℂ → ℂ} {D : Fin s → Fin s → ℝ}
    (H : PlanoTorres s U L v) (hf : ∀ σ, H.admite σ)
    (hs : ∀ e ∈ fibrasFila U L, v e = 0 → ∀ z, x e z = 0)
    (hv : ∀ a ∈ H.V, ∀ z, x {a} z = 1)
    (hx : ∀ i j z, x (H.par i j) z = (s:ℂ)⁻¹ + z * (centrada D (i,j):ℂ)) :
    particionMascara U x L = perDisco D := by
  funext z
  unfold particionMascara Zfila perDisco
  have hsu : univ.image H.cub ⊆ familiaFila U L := by
    intro X hX
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hX
    exact H.valida (hf σ)
  have hzero (X) (hX : X ∈ familiaFila U L) (hout : X ∉ univ.image H.cub) :
      (∏ e ∈ X, x e z) = 0 := by
    by_contra hh
    have hp : (∏ e ∈ X, v e) ≠ 0 := by
      intro hz
      obtain ⟨e,he,he'⟩ := prod_eq_zero_iff.mp hz
      exact hh (prod_eq_zero he (hs e ((enFamilia.mp hX).1 he) he' z))
    obtain ⟨σ,_,hσ⟩ := H.recupera hX hp
    exact hout (mem_image.mpr ⟨σ,mem_univ _,hσ⟩)
  rw [← sum_subset hsu hzero,sum_image H.inyectivaCub.injOn]
  refine sum_congr rfl fun σ _ => ?_
  rw [PlanoTorres.cub,prod_union]
  · have h1 : (∏ e ∈ H.V.image (fun v => ({v} : Finset ℕ)), x e z) = 1 := by
      apply prod_eq_one
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact hv a ha z
    rw [h1,one_mul,prod_image]
    · exact prod_congr rfl fun i _ => hx i _ z
    · intro i _ j _ h
      change H.par i (σ i) = H.par j (σ j) at h
      apply (H.enParFila i j (σ j)).mp
      rw [← h]
      exact (H.enParFila _ _ _).mpr rfl
  · apply disjoint_left.mpr
    intro e he he'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,hi⟩ := mem_image.mp he'
    exact H.fueraPar a ha i (σ i) (hi.symm ▸ mem_singleton_self a)

theorem aperturaAxial {U : Finset (Finset ℕ)} {L : Finset ℕ} {v : Finset ℕ → ℝ}
    {x : Finset ℕ → ℂ → ℂ} {D : Fin s → Fin s → ℝ} {P : ℂ → ℂ} {K : ℝ}
    (H : PlanoTorres s U L v) (hf : ∀ σ, H.admite σ)
    (hs : ∀ e ∈ fibrasFila U L, v e = 0 → ∀ z, x e z = 0)
    (hv : ∀ a ∈ H.V, ∀ z, x {a} z = 1)
    (hx : ∀ i j z, x (H.par i j) z = (s:ℂ)⁻¹ + z * (centrada D (i,j):ℂ))
    (hk : 1 ≤ K) (hr : 0 ≤ r) (ha : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (hn : ∀ e ∈ U, e.Nonempty) (h : Realiza U L x P r b K J n) :
    Apertura (perDisco D) P r b (baseDiagramas*K^18) J n := by
  rw [← particionAxial H hf hs hv hx]
  exact aperturaRealizada hk hr ha hn h


/-- El mismo polinomio de los emparejamientos parciales en argumento
    complejo. La dilatación preserva su argumento exactamente. -/
def parcialesZ (D : Fin s → Fin s → ℝ) (y : ℂ) : ℂ :=
  ∑ U ∈ parciales s, y^U.card * ((∏ e ∈ U, centrada D e : ℝ):ℂ)

theorem normaIntegrando (D : Fin s → Fin s → ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖integrando D z t‖ = densidad s t * ‖parcialesZ D (Complex.ofReal ((s:ℝ)/t)*z)‖ := by
  have he : integrando D z t =
      (densidad s t:ℂ) * parcialesZ D (Complex.ofReal ((s:ℝ)/t)*z) := by
    unfold integrando parcialesZ
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_pow]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ densidad s t by unfold densidad; positivity)]

theorem cambiaDensidad (s : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    densidad s t = Real.exp ((a-1)*t - (s:ℝ)*Real.log a) * densidad s (a*t) := by
  have hp : a^s = Real.exp ((s:ℝ)*Real.log a) := by
    rw [Real.exp_nat_mul,Real.exp_log ha]
  unfold densidad
  rw [mul_pow,hp,← mul_div_assoc,← mul_assoc,← mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  rw [show (a-1)*t - (s:ℝ)*Real.log a + -(a*t) + (s:ℝ)*Real.log a = -t by ring]

theorem dilataGamma (D : Fin s → Fin s → ℝ) (z : ℂ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    ‖integrando D z t‖ = Real.exp ((a-1)*t - (s:ℝ)*Real.log a) *
      ‖integrando D ((a:ℂ)*z) (a*t)‖ := by
  have he : (s:ℝ)/(a*t) * a = s/t := by field_simp; ring
  rw [normaIntegrando D z ht,normaIntegrando D _ (mul_pos ha ht),
    ← mul_assoc (Complex.ofReal ((s:ℝ)/(a*t))) (a:ℂ) z,← Complex.ofReal_mul,he,
    cambiaDensidad s ha t,mul_assoc]

theorem densidadUno (s : ℕ) :
    IntegrableOn (densidad s) (Set.Ioi 0) ∧
      (∫ t : ℝ in Set.Ioi 0, densidad s t) = 1 := by
  have hp : (s.factorial:ℝ) ≠ 0 := by positivity
  simpa only [pow_zero,one_mul,mul_one,Nat.sub_zero,div_self hp] using
    momento (Nat.zero_le s) 1

/-- Para t por debajo del centro se paga la integral a radio aR,
    multiplicada por exp(-cs). En la zona central se acota directamente
    el polinomio. No se toman valores absolutos término a término. -/
theorem mayorantePorDilatacion {D : Fin s → Fin s → ℝ} {P : ℂ → ℂ}
    {a β c M W : ℝ} (ha : 1 ≤ a) (hβ : 0 < β) (hM : 0 ≤ M)
    (hc : c ≤ Real.log a - (a-1)*β)
    (hB : (M+1)*Real.exp W ≤ B)
    (hp : ∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W)
    (hcentro : ∀ y : ℂ, ‖y‖ ≤ R/β → ‖parcialesZ D y‖ ≤ M)
    (hgrande : ∀ w : ℂ, ‖w‖ ≤ a*R →
      (∫ t : ℝ in Set.Ioi 0, ‖integrando D w t‖) ≤ Real.exp (c*s)) :
    Mayorante D P R B := by
  have ha' := zero_lt_one.trans_le ha
  refine ⟨M+1,W,hB,fun z hz => ⟨hp z hz,?_⟩⟩
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have hR := (norm_nonneg z).trans hz'
  let F (t : ℝ) := ‖integrando D ((a:ℂ)*z) t‖
  let k := Real.exp (-(c*s))
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have hF : IntegrableOn (fun t => F (a*t)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff F 0 ha',mul_zero]
    exact Integrable.norm (integrableDisco D _)
  have hG : IntegrableOn (fun t => M * densidad s t + k * F (a*t)) (Set.Ioi 0) :=
    (Integrable.const_mul (densidadUno s).1 M).add (Integrable.const_mul hF k)
  have hI : IntegrableOn (fun t => ‖integrando D z t‖) (Set.Ioi 0) :=
    Integrable.norm (integrableDisco D z)
  refine (setIntegral_mono_on hI hG measurableSet_Ioi ?_).trans ?_
  · intro t ht
    have ht' : 0 < t := ht
    have hd : 0 ≤ densidad s t := by unfold densidad; positivity
    by_cases h : β*(s:ℝ) ≤ t
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hk (norm_nonneg _))
      rw [normaIntegrando D z ht',mul_comm M]
      refine mul_le_mul_of_nonneg_left (hcentro _ ?_) hd
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hst : (s:ℝ)/t ≤ β⁻¹ := by
        rw [div_le_iff₀ ht',inv_mul_eq_div,le_div_iff₀ hβ,mul_comm]
        exact h
      exact (mul_le_mul hst hz' (norm_nonneg _) (by positivity)).trans_eq
        (inv_mul_eq_div _ _)
    · refine le_add_of_nonneg_of_le (mul_nonneg hM hd) ?_
      rw [dilataGamma D z ha' ht']
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr ha)]
  · rw [integral_add (Integrable.const_mul (densidadUno s).1 M) (Integrable.const_mul hF k),
      integral_const_mul,integral_const_mul,(densidadUno s).2,mul_one,
      integral_comp_mul_left_Ioi F 0 ha',mul_zero,smul_eq_mul]
    have hw : ‖(a:ℂ)*z‖ ≤ a*R := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
      exact mul_le_mul_of_nonneg_left hz' ha'.le
    have hsmall : a⁻¹ * (∫ t : ℝ in Set.Ioi 0, F t) ≤ Real.exp (c*s) :=
      (mul_le_mul_of_nonneg_left (hgrande _ hw) (inv_nonneg.mpr ha'.le)).trans
        (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ha))
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsmall hk).trans_eq ?_)
    unfold k
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]


/-- En un solo radio R' mayor que R se pide que el polinomio sin la
    densidad esté acotado y que su integral absoluta crezca a lo sumo
    como exp(C√s). El umbral no depende de la matriz. -/
theorem mayoranteDeCrecimiento {R' M W : ℝ} (C : ℝ)
    (hR : 0 < R) (hR' : R < R') (hM : 0 ≤ M) (hB : (M+1)*Real.exp W ≤ B) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ),
      (∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      (∀ y : ℂ, ‖y‖ ≤ R' → ‖parcialesZ D y‖ ≤ M) →
      (∀ w : ℂ, ‖w‖ ≤ R' →
        (∫ t : ℝ in Set.Ioi 0, ‖integrando D w t‖) ≤ Real.exp (C*Real.sqrt s)) →
      Mayorante D P R B := by
  let a := R'/R
  let c := Real.log a - (a-1)*a⁻¹
  have ha : 1 < a := (one_lt_div hR).mpr hR'
  have ha' := zero_lt_one.trans ha
  have hc : 0 < c := by
    have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr ha') (by
      intro h
      exact ha.ne' (inv_eq_one.mp h))
    rw [Real.log_inv] at h
    unfold c
    rw [sub_mul,mul_inv_cancel₀ ha'.ne',one_mul]
    linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((C/c)^2)] with s hs
  intro D P hp hcen hcre
  have he : a*R = R' := div_mul_cancel₀ _ hR.ne'
  refine mayorantePorDilatacion (a:=a) (β:=a⁻¹) (c:=c)
    ha.le (inv_pos.mpr ha') hM le_rfl hB hp ?_ ?_
  · rw [div_inv_eq_mul,mul_comm R,he]
    exact hcen
  · rw [he]
    intro w hw
    refine (hcre w hw).trans (Real.exp_le_exp.mpr ?_)
    have hx := (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le hs)
    calc
      _ ≤ (Real.sqrt s*c)*Real.sqrt s :=
        mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _)
      _ = c*s := by rw [mul_comm (Real.sqrt s),mul_assoc,Real.mul_self_sqrt (by positivity)]


end Llegada

end
end ReinasComponentes
