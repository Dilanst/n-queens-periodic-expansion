import ReinasNudos
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Logaritmo local en la banda y una subdivisión común del radio. -/
namespace ReinasTransferencias.Radio
open ReinasNudos ReinasNudos.Disco ReinasFisica.Coordenadas ReinasEtiquetas.Integral
open scoped Classical Topology Matrix.L2OpNorm
open Finset Filter Metric
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 1800

theorem localBanda (b a : ℝ) :
    ∃ (g : Banda b a → Banda b a) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
    ∀ f : Banda b a, ‖f-1‖ < ε → AnalyticAt ℂ g f ∧
      ∀ y, g f y = Complex.log (f y) := by
  let e := ContinuousLinearEquiv.refl ℂ (Banda b a)
  have hf : HasStrictFDerivAt (NormedSpace.exp ℂ)
      (e : Banda b a →L[ℂ] Banda b a) 0 := hasStrictFDerivAt_exp_zero (𝕂:=ℂ) (𝔸:=Banda b a)
  let p := hf.toPartialHomeomorph (NormedSpace.exp ℂ)
  have hs : (0:Banda b a) ∈ p.source := hf.mem_toPartialHomeomorph_source
  have he : p 0 = 1 := by change NormedSpace.exp ℂ (0:Banda b a) = 1; simp
  have hi := p.analyticAt_symm' hs (NormedSpace.exp_analytic (𝕂:=ℂ) 0)
    hf.hasFDerivAt.fderiv
  have hzero := p.left_inv hs
  have ht := p.map_source hs
  rw [he] at hi hzero ht
  have hV : ∀ᶠ f in 𝓝 (1:Banda b a),
      AnalyticAt ℂ p.symm f ∧ f ∈ p.target ∧ ‖p.symm f‖ < Real.pi := by
    have hlt : ‖p.symm 1‖ < Real.pi := by rw [hzero,norm_zero]; exact Real.pi_pos
    exact hi.eventually_analyticAt.and ((p.open_target.eventually_mem ht).and
      (hi.continuousAt.norm.eventually (gt_mem_nhds hlt)))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨p.symm,min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro f hf'
  obtain ⟨h₁,h₂,h₃⟩ := hh (show f ∈ ball (1:Banda b a) r from
    mem_ball.mpr (by rw [dist_eq_norm];exact lt_of_lt_of_le hf' (min_le_left _ _)))
  refine ⟨h₁,fun y => ?_⟩
  have hv := ((p.symm f).norm_coe_le_norm y).trans_lt h₃
  have him := (Complex.abs_im_le_norm (p.symm f y)).trans_lt hv
  have hq : Complex.exp (p.symm f y) = f y := by
    rw [← evalExp]
    exact congrArg (fun h : Banda b a => h y) (p.right_inv h₂)
  exact ((congrArg Complex.log hq).symm.trans
    (Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le)).symm

variable {s N : ℕ} {q R ρ ε : ℝ}

def punto (N i : ℕ) : ℝ := (i:ℝ)/N

theorem entre (i : ℕ) (hi : i ≤ N) : punto N i ∈ Set.Icc (0:ℝ) 1 := by
  unfold punto
  refine ⟨by positivity,?_⟩
  exact div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)

theorem salta (hn : 0 < N) (i : ℕ) :
    dist (punto N (i+1)) (punto N i) = 1/(N:ℝ) := by
  rw [Real.dist_eq,punto,punto,Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left,
    abs_of_pos (by positivity)]

def paso (N i : ℕ) (z : ℂ) := (punto N i:ℂ)*z

theorem alDisco (z : ℂ) {i : ℕ} (hi : i ≤ N) : ‖paso N i z‖ ≤ ‖z‖ := by
  rw [paso,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (entre i hi).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (entre i hi).2

def d (A : Mat s) (t : ℝ) := (1+(t:ℂ) • A).det

theorem unidad (A : Mat s) (ha : ‖A‖ ≤ q) (hq : q < 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : d A t ≠ 0 := by
  have hn : ‖-((t:ℂ) • A)‖ < 1 := by
    rw [norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (ha.trans_lt hq)
  have hu : IsUnit (1 + (t:ℂ) • A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem pasos {X : Type} [MetricSpace X] (KX : Set X) (hkx : IsCompact KX)
    (F : X → ℝ → ℂ) (hf : Continuous (fun p : X × ℝ => F p.1 p.2))
    (hno : ∀ A ∈ KX, ∀ t ∈ Set.Icc (0:ℝ) 1, F A t ≠ 0)
    (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ A ∈ KX, ∀ i < N,
      ‖F A (punto N (i+1))/F A (punto N i)-1‖ < ε := by
  let I := Set.Icc (0:ℝ) 1
  let K := I ×ˢ (I ×ˢ KX)
  let G : ℝ × ℝ × X → ℂ := fun z => F z.2.2 z.1 / F z.2.2 z.2.1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hkx)
  have hg : ContinuousOn G K := by
    apply ContinuousOn.div
    · exact (hf.comp (continuous_snd.snd.prodMk continuous_fst)).continuousOn
    · exact (hf.comp (continuous_snd.snd.prodMk continuous_snd.fst)).continuousOn
    · intro z hz
      exact hno z.2.2 hz.2.2 _ hz.2.1
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hg) ε he
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  have hn' : 0 < N := by exact_mod_cast (by positivity : (0:ℝ) < 1/δ).trans hn
  refine ⟨N,hn',?_⟩
  intro A hA i hi
  have hA' := hA
  have ht := entre i hi.le
  have hstep : 1/(N:ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  have hdist : dist (punto N (i+1),punto N i,A) (punto N i,punto N i,A) < δ := by
    rw [Prod.dist_eq,dist_self,salta hn']
    exact max_lt hstep hδ
  have he' := hh _ ⟨entre _ hi,ht,hA'⟩ _ ⟨ht,ht,hA'⟩ hdist
  simpa only [G,dist_eq_norm,div_self (hno A hA _ ht)] using he'

theorem malla (s : ℕ) (hq : q < 1) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ A : Mat s, ‖A‖ ≤ q → ∀ i < N,
      ‖d A (punto N (i+1))/d A (punto N i)-1‖ < ε := by
  have hd : Continuous (fun p : Mat s × ℝ => d p.1 p.2) := by
    have hm : Continuous (fun p : Mat s × ℝ => 1 + (p.2:ℂ) • p.1) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst)
    exact hm.matrix_det
  obtain ⟨N,hN,h⟩ := pasos _ (isCompact_closedBall (0:Mat s) q) d hd
    (fun A hA => unidad A (mem_closedBall_zero_iff.mp hA) hq) he
  exact ⟨N,hN,fun A hA => h A (mem_closedBall_zero_iff.mpr hA)⟩

def coc (x : E s) (A : Mat s) (N i : ℕ) (z : ℂ) :=
  (Disco.den x A (paso N (i+1) z)).det/(Disco.den x A (paso N i z)).det

theorem identidad (x : E s) (A : Mat s) (N i : ℕ) (z : ℂ) :
    (Disco.den x A (paso N i z)).det = d (z • sim x A) (punto N i) := by
  rw [Disco.intercambio,d,smul_smul,paso]

theorem conjunto (s : ℕ) (hg : R*ρ < 1) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : E s) (A : Mat s), ‖sim x A‖ ≤ ρ →
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ i < N, ‖coc x A N i z-1‖ < ε := by
  obtain ⟨N,hN,hm⟩ := malla s hg he
  refine ⟨N,hN,?_⟩
  intro x A ha z hz i hi
  rw [coc,identidad,identidad]
  apply hm _ _ _ hi
  rw [norm_smul]
  exact mul_le_mul hz ha (norm_nonneg _) ((norm_nonneg _).trans hz)

end
end ReinasTransferencias.Radio


/-! Una única elección analítica en todo el disco y en la banda de integración. -/
namespace ReinasTransferencias.Rama
open ReinasNudos ReinasNudos.Disco ReinasFisica.Coordenadas ReinasEtiquetas.Integral
open ReinasCatalogo Finset Filter Metric Radio
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
variable {s N i : ℕ} {b a c R C ρ : ℝ} {x : E s} {A : Mat s} {z : ℂ}

def fase (x : E s) (A : Mat s) (N : ℕ) (z : ℂ) : ℂ :=
  (-1/2:ℂ) * ∑ i ∈ range N, Complex.log (coc x A N i z)

theorem inicio (x : E s) (A : Mat s) (N : ℕ) : fase x A N 0 = 0 := by
  simp [fase,coc,paso,den]

theorem noNulo (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R)
    (hi : i ≤ N) : (den x A (paso N i z)).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (Disco.unidad hop hg ((alDisco z hi).trans hz))).ne_zero

theorem telescopio (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R)
    (hN : 0 < N) : Complex.exp (-2 * fase x A N z) = (den x A z).det := by
  have aux (l : ℕ) (hl : l ≤ N) :
      Complex.exp (∑ i ∈ range l, Complex.log (coc x A N i z)) =
        (den x A (paso N l z)).det := by
    induction l with
    | zero => simp [paso,Radio.punto,den]
    | succ l ih =>
      have h := noNulo hop hg hz (Nat.le_of_succ_le hl)
      rw [sum_range_succ,Complex.exp_add,ih (Nat.le_of_succ_le hl),coc,
        Complex.exp_log (div_ne_zero (noNulo hop hg hz hl) h),mul_div_cancel₀ _ h]
  have hfin : paso N N z = z := by
    simp [paso,Radio.punto,div_self (by positivity : (N:ℝ) ≠ 0)]
  rw [fase,← mul_assoc,show (-2:ℂ) * (-1/2) = 1 by norm_num,one_mul,aux N le_rfl,hfin]

theorem radioAnalitico (x : E s) (A : Mat s) (N i : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun u => (den x A (paso N i u)).det) z := by
  apply Disco.determinante (D := fun u => den x A (paso N i u))
  intro j k
  simp only [den, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,paso]
  exact analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_mul analyticAt_const)

theorem campoAnalitico {F : E s → Mat s} (h : ∀ j k, AnalyticAt ℂ (fun y => F y j k) x)
    (z : ℂ) : AnalyticAt ℂ (fun y => (den y (F y) z).det) x := by
  apply Disco.determinante (D := fun y => den y (F y) z)
  intro j k
  simp only [den, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,base,Matrix.mul_diagonal]
  exact analyticAt_const.fun_add (analyticAt_const.fun_mul ((h j k).fun_mul (Masa.regular k x)))

def factor (b a : ℝ) (N i : ℕ) (x : E s) (A : Mat s) : Banda b a :=
  (denB b a x ((Radio.punto N i : ℂ) • A)).det

theorem lee (x : E s) (A : Mat s) (N i : ℕ) (y : ↥(Set.Icc b a)) :
    factor b a N i x A y = (den x A (paso N i y.val)).det := by
  change Disco.punto y (denB b a x ((Radio.punto N i:ℂ) • A)).det = _
  rw [AlgHom.map_det,evalDen,den,base,smul_mul_assoc,smul_smul,mul_comm,← paso]
  rfl

theorem magnitud (hb : 0 < b) (ha : a ≤ R) (y : ↥(Set.Icc b a)) : ‖(y.val:ℂ)‖ ≤ R := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hb.trans_le y.property.1)]
  exact y.property.2.trans ha

theorem invertible (hb : 0 < b) (ha : a ≤ R) (hop : ‖sim x A‖ ≤ ρ)
    (hg : R*ρ < 1) (hi : i ≤ N) : IsUnit (factor b a N i x A) := by
  apply (ContinuousMap.isUnit_iff_forall_isUnit _).mpr
  intro y
  rw [lee]
  exact isUnit_iff_ne_zero.mpr (noNulo hop hg (magnitud hb ha y) hi)

theorem factorAnalitico {F : E s → Mat s} (b a : ℝ) (N i : ℕ)
    (h : ∀ j k, AnalyticAt ℂ (fun y => F y j k) x) :
    AnalyticAt ℂ (fun y => factor b a N i y (F y)) x := by
  apply Disco.determinante (D := fun y => denB b a y ((Radio.punto N i:ℂ) • F y))
  apply regularBase (F := fun y => (Radio.punto N i:ℂ) • F y)
  intro j k
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact analyticAt_const.fun_mul (h j k)

def cocB (b a : ℝ) (N i : ℕ) (x : E s) (A : Mat s) :=
  factor b a N (i+1) x A * Ring.inverse (factor b a N i x A)

theorem lec (hb : 0 < b) (ha : a ≤ R) (hop : ‖sim x A‖ ≤ ρ)
    (hg : R*ρ < 1) (hi : i ≤ N) (y : ↥(Set.Icc b a)) :
    cocB b a N i x A y = coc x A N i y.val := by
  have hm := Ring.mul_inverse_cancel _ (invertible hb ha hop hg hi)
  have h' := congrArg (fun f : Banda b a => f y) hm
  change factor b a N i x A y * Ring.inverse (factor b a N i x A) y = 1 at h'
  rw [cocB,ContinuousMap.mul_apply,lee,coc,← lee x A N i y]
  apply (eq_div_iff (isUnit_iff_ne_zero.mp ((ContinuousMap.isUnit_iff_forall_isUnit _).mp
    (invertible hb ha hop hg hi) y))).mpr
  rw [mul_assoc,mul_comm _ (factor b a N i x A y),h',mul_one]

theorem cocAnalitico {F : E s → Mat s} (hb : 0 < b) (ha : a ≤ R)
    (h : ∀ j k, AnalyticAt ℂ (fun y => F y j k) x)
    (hop : ‖sim x (F x)‖ ≤ ρ) (hg : R*ρ < 1) (hi : i ≤ N) :
    AnalyticAt ℂ (fun y => cocB b a N i y (F y)) x := by
  apply AnalyticAt.fun_mul (factorAnalitico b a N (i+1) h)
  exact AnalyticAt.comp' (f := fun y => factor b a N i y (F y)) (x := x)
    (analyticOnNhd_inverse (𝕜 := ℂ) _ (invertible hb ha hop hg hi)) (factorAnalitico b a N i h)

theorem existe (P : BloqueBase s c C ρ) (hb : 0 < b) (ha : a ≤ R) (hR : 1 ≤ R)
    (hg : R*ρ < 1) : Nonempty (Paso.Logaritmo P b a R) := by
  obtain ⟨g,ε,he,he',hl⟩ := localBanda b a
  obtain ⟨N,hN,hm⟩ := conjunto s hg he
  have ht (x : E s) (hx : x ∈ ball (0:E s) (c*s)) (z : ℂ) (hz : ‖z‖ ≤ R)
      (i : ℕ) (hi : i < N) : coc x (P.A x) N i z ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm]
    exact (hm x _ (P.operador x hx) z hz i hi).trans_le he'
  have hB (x : E s) (hx : x ∈ ball (0:E s) (c*s)) (i : ℕ) (hi : i < N) :
      ‖cocB b a N i x (P.A x) - 1‖ < ε := by
    apply (ContinuousMap.norm_lt_iff _ he).mpr
    intro y
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply,lec hb ha (P.operador x hx) hg hi.le]
    exact hm x _ (P.operador x hx) _ (magnitud hb ha y) i hi
  let B := fun x => (-1/2:ℂ) • ∑ i ∈ range N, g (cocB b a N i x (P.A x))
  refine ⟨⟨fun x => fase x (P.A x) N,fun x => NormedSpace.exp ℂ (B x),
    fun x _ => inicio x _ N,?_,?_,?_,?_,?_⟩⟩
  · intro x hx z hz
    have hgr : ‖z‖*ρ < 1 := (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz)
      ((norm_nonneg _).trans (P.operador x hx))).trans_lt hg
    have hp : ContinuousAt (fun u : ℂ => ‖u‖*ρ) z := by fun_prop
    filter_upwards [hp.eventually (gt_mem_nhds hgr)] with y hy
    exact telescopio (P.operador x hx) (R := ‖y‖) hy le_rfl hN
  · intro x hx z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    apply AnalyticAt.fun_mul analyticAt_const
    apply Finset.analyticAt_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact ((radioAnalitico x (P.A x) N (i+1) z).fun_div
      (radioAnalitico x (P.A x) N i z) (noNulo (P.operador x hx) hg hz' hi'.le)).clog
      (ht x hx z hz' i hi')
  · intro x hx
    have hz : ‖(1:ℂ)‖ ≤ R := by simpa using hR
    have h := fun j k => P.regular j k x hx
    apply AnalyticAt.fun_mul analyticAt_const
    apply Finset.analyticAt_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact ((campoAnalitico (F := P.A) h (paso N (i+1) 1)).fun_div
      (campoAnalitico (F := P.A) h (paso N i 1)) (noNulo (P.operador x hx) hg hz hi'.le)).clog
      (ht x hx 1 hz i hi')
  · intro x hx
    refine AnalyticAt.comp' (f := B) (NormedSpace.exp_analytic (𝕂:=ℂ) (B x)) ?_
    apply AnalyticAt.fun_smul analyticAt_const
    apply Finset.analyticAt_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact AnalyticAt.comp' (f := fun y => cocB b a N i y (P.A y))
      (hl _ (hB x hx i hi')).1 (cocAnalitico (F := P.A) hb ha
        (fun j k => P.regular j k x hx) (P.operador x hx) hg hi'.le)
  · intro x hx y
    rw [evalExp]
    congr 1
    unfold B fase
    rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [(hl _ (hB x hx i hi')).2 y,lec hb ha (P.operador x hx) hg hi'.le]

end
end ReinasTransferencias.Rama



/-! Del logaritmo de activación a las caras con la misma constante.
Las configuraciones que proyectan sobre una misma fila se cuentan por su
imagen, sin suponer que la proyección sea inyectiva. -/
namespace ReinasTransferencias.Activa
open Finset Filter Metric ReinasInserta
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 750000

variable {ι : Type} [DecidableEq ι] {m : ℕ} (A : Finset ι) (π : ι → Fin m)
  (w : Finset ι → ℂ)

def poli (x : Fin m → ℂ) := ∑ U ∈ A.powerset, w U * ∏ i ∈ U.image π, x i

def F (Y : Finset (Fin m)) (z : ℂ) := poli A π w (z • bandera Y)

def precio : ℝ := ∑ U ∈ A.powerset, ‖w U‖ * 4^U.card

theorem lectura (Y : Finset (Fin m)) (z : ℂ) :
    F A π w Y z = ∑ U ∈ A.powerset, if U.image π ⊆ Y then w U * z^(U.image π).card else 0 := by
  unfold F poli
  apply sum_congr rfl
  intro U _
  split
  · next h =>
      have hv (i) (hi : i ∈ U.image π) : (z • bandera Y) i = z := by
        simp [bandera,h hi]
      rw [prod_congr rfl hv,prod_const]
  · next h =>
      obtain ⟨i,hi,hj⟩ := Set.not_subset.mp (show ¬(↑(U.image π) : Set (Fin m)) ⊆ ↑Y from h)
      have hj' : i ∉ Y := hj
      rw [prod_eq_zero (show i ∈ U.image π from hi) (by simp [bandera,hj']),mul_zero]

theorem comun : GermenComun (F A π w) := by
  refine ⟨poli A π w,?_,fun _ => Eventually.of_forall (fun _ => rfl)⟩
  apply Finset.analyticAt_sum
  intro U _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt _

theorem regular (Y : Finset (Fin m)) :
    DifferentiableOn ℂ (F A π w Y) (closedBall 0 4) := by
  intro z _
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  unfold F poli
  apply Finset.analyticAt_sum
  intro U _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  exact analyticAt_id.fun_mul analyticAt_const

theorem disco (Y : Finset (Fin m)) (z : ℂ) (hz : ‖z‖ = 4) :
    ‖F A π w Y z‖ ≤ precio A w := by
  rw [lectura]
  refine (norm_sum_le _ _).trans (sum_le_sum fun U _ => ?_)
  split
  · rw [norm_mul,norm_pow,hz]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) card_image_le) (norm_nonneg _)
  · rw [norm_zero]
    positivity

theorem grado (j : ℕ) :
    gradoActivo univ (fun Y => coefActivo (F A π w Y) j) j :=
  gradoDeGermen (regular A π w) (comun A π w) j

theorem origen (Y : Finset (Fin m)) :
    F A π w Y 1 = ∑ U ∈ A.powerset, if U.image π ⊆ Y then w U else 0 := by
  simp [lectura]

end
end ReinasTransferencias.Activa

