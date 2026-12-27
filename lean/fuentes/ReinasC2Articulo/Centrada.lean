import ReinasFibras.Lineas
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Prod

/-! Artículo 6, apéndice D, lema de la malla centrada. -/
namespace ReinasC2Articulo.Centrada
open Finset Filter Topology MeasureTheory ReinasFirmada
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 850000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {P : Set E} {R : ℝ} {ι : Type}
  {K : ℝ≥0}

/-- Baldosas disjuntas en una región de medida finita. Las usadas para las fibras
son productos de baldosas de la base e intervalos semiabiertos. -/
structure Baldosas (P : Set E) (s : ℕ → Finset ι) (U : ℕ → ι → Set E) : Prop where
  medible : ∀ n, 0 < n → ∀ i ∈ s n, MeasurableSet (U n i)
  dentro : ∀ n, 0 < n → ∀ i ∈ s n, U n i ⊆ P
  unica : ∀ n, 0 < n → ∀ i ∈ s n, ∀ j ∈ s n, ∀ x ∈ U n i, x ∈ U n j → i = j

variable {s : ℕ → Finset ι} {U : ℕ → ι → Set E}

/-- El error ya incluye el factor n. La hipótesis local sólo compara valores
en un entorno de radio R/n con una función afín cualquiera. -/
theorem limite (hP : μ P < ⊤) (hR : 0 < R) (hU : Baldosas P s U)
    {f : E → ℝ} {S : Set E} (hf : LipschitzOnWith K f S) (e : ℕ → ι → ℝ)
    (hc : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, ∀ x ∈ U n i, ∀ (u : ℝ) (D : E →L[ℝ] ℝ)
      (δ : ℝ), 0 ≤ δ → (∀ z ∈ S, ‖z - x‖ ≤ R / n →
        |f z - (u + D z)| ≤ δ / n) → |e n i| ≤ 4 * δ) :
    Tendsto (fun n => ∑ i ∈ s n, μ.real (U n i) * e n i) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (μ.restrict P) := ⟨by rw [Measure.restrict_apply_univ]; exact hP⟩
  obtain ⟨g,hg,he⟩ := hf.extend_real
  let F (n : ℕ) (x : E) := ∑ i ∈ s n, (U n i).indicator (fun _ => e n i) x
  have localiza (n : ℕ) (hn : 0 < n) (x : E) :
      F n x = 0 ∨ ∃ i ∈ s n, x ∈ U n i ∧ F n x = e n i := by
    by_cases h : ∃ i ∈ s n, x ∈ U n i
    · obtain ⟨i,hi,hx⟩ := h
      right
      refine ⟨i,hi,hx,?_⟩
      unfold F
      rw [sum_eq_single_of_mem i hi,Set.indicator_of_mem hx]
      exact fun j hj hji => Set.indicator_of_not_mem
        (fun h' => hji (hU.unica n hn j hj i hi x h' hx)) _
    · left
      exact sum_eq_zero fun i hi => Set.indicator_of_not_mem (fun h' => h ⟨i,hi,h'⟩) _
  have hi (n : ℕ) (hn : 0 < n) (i : ι) (his : i ∈ s n) :
      Integrable ((U n i).indicator (fun _ => e n i)) (μ.restrict P) :=
    (integrable_const _).indicator (hU.medible n hn i his)
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ.restrict P, ‖F n x‖ ≤ 4 * (K:ℝ) * R := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun x => ?_
    rcases localiza n hn x with h|⟨i,his,hx,h⟩
    · rw [h,norm_zero]; positivity
    rw [h,Real.norm_eq_abs,mul_assoc]
    apply hc n hn i his x hx (g x) 0 _ (by positivity)
    intro z hz hd
    rw [he hz,ContinuousLinearMap.zero_apply,add_zero,← Real.norm_eq_abs]
    exact (hg.norm_sub_le z x).trans ((mul_le_mul_of_nonneg_left hd K.2).trans_eq
      (mul_div_assoc _ _ _).symm)
  have hlim : ∀ᵐ x ∂μ.restrict P, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ:=μ))] with x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let D := fderiv ℝ g x
    have hd : HasFDerivAt g D x := hx.hasFDerivAt
    obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp
      ((hasFDerivAtFilter_iff_isLittleO.mp hd).bound (show 0 < ε / 8 / R by positivity))
    have ht : Tendsto (fun n : ℕ => R / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds hr),eventually_gt_atTop 0] with n hnr hn
    rcases localiza n hn x with h|⟨i,his,hu,h⟩
    · rw [h,dist_self]; exact hε
    rw [h,Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt (hc n hn i his x hu (g x - D x) D (ε/8) (by positivity) ?_)
      (by linarith)
    intro z hz hzx
    have hm : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm]; exact hzx.trans_lt hnr
    have ha : ‖g z - g x - D (z-x)‖ ≤ ε / 8 / R * ‖z-x‖ := hsmall hm
    rw [he hz,show g z - (g x - D x + D z) = g z - g x - D (z-x) by rw [map_sub]; ring,
      ← Real.norm_eq_abs]
    exact ha.trans ((mul_le_mul_of_nonneg_left hzx (by positivity : 0 ≤ ε/8/R)).trans_eq
      (by field_simp; ring))
  have ht := tendsto_integral_filter_of_dominated_convergence (μ:=μ.restrict P)
    (F:=F) (f:=fun _ => (0:ℝ)) (fun _ => 4 * (K:ℝ) * R)
    ((eventually_gt_atTop 0).mono fun n hn =>
      (integrable_finset_sum (s n) (hi n hn)).aestronglyMeasurable)
    hdom (integrable_const _) hlim
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold F
  rw [integral_finset_sum (s n) (hi n hn)]
  refine sum_congr rfl fun i his => ?_
  rw [setIntegral_indicator (hU.medible n hn i his),
    Set.inter_eq_self_of_subset_right (hU.dentro n hn i his),setIntegral_const,smul_eq_mul]

variable {c : ℕ → ι → E}

/-- Datos geométricos de las baldosas de la base, de dimensión posiblemente cero.
La igualdad de los primeros momentos expresa que el centro es el baricentro. -/
structure Base (μ : Measure E) (P : Set E) (R : ℝ) (s : ℕ → Finset ι)
    (U : ℕ → ι → Set E) (c : ℕ → ι → E) : Prop extends Baldosas P s U where
  compacto : IsCompact P
  radio : 1 ≤ R
  centro : ∀ n, 0 < n → ∀ i ∈ s n, c n i ∈ U n i
  diam : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, ∀ x ∈ U n i, ∀ z ∈ U n i, ‖z - x‖ ≤ R / n
  positiva : ∀ n, 0 < n → ∀ i ∈ s n, 0 < μ.real (U n i)
  momento : ∀ n, 0 < n → ∀ i ∈ s n, ∀ D : E →L[ℝ] ℝ,
    (∫ x in U n i, D x ∂μ) = μ.real (U n i) * D (c n i)

/-- Primera comparación del lema, por las baldosas centradas de la base. -/
theorem base (B : Base μ P R s U c) {g : E → ℝ} (hg : LipschitzWith K g)
    (hs : ∀ n, 0 < n → ∀ x, x ∉ ⋃ i ∈ s n, U n i → g x = 0) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((∑ i ∈ s n, μ.real (U n i) * g (c n i)) -
      ∫ x, g x ∂μ)) atTop (𝓝 0) := by
  let e (n : ℕ) (i : ι) := (n:ℝ) * (g (c n i) - (∫ x in U n i, g x ∂μ) / μ.real (U n i))
  have hi (n : ℕ) (hn : 0 < n) (i : ι) (his : i ∈ s n) {a : E → ℝ} (ha : Continuous a) :
      IntegrableOn a (U n i) μ :=
    (ha.continuousOn.integrableOn_compact B.compacto).mono_set (B.dentro n hn i his)
  have ht : Tendsto (fun n => ∑ i ∈ s n, μ.real (U n i) * e n i) atTop (𝓝 0) := by
    refine limite B.compacto.measure_lt_top (zero_lt_one.trans_le B.radio) B.toBaldosas
      (hg.lipschitzOnWith (s:=Set.univ)) e ?_
    intro n hn i his x hx u D δ hδ he
    have hnp : (0:ℝ) < n := by exact_mod_cast hn
    have hp := B.positiva n hn i his
    let a (z : E) := u + D z
    have ha : Continuous a := continuous_const.add D.continuous
    have hv (z : E) (hz : z ∈ U n i) : |g z - a z| ≤ δ/n :=
      he z (Set.mem_univ _) (B.diam n hn i his x hx z hz)
    have h₁ := hv _ (B.centro n hn i his)
    have h₂ : |∫ z in U n i, g z - a z ∂μ| ≤ (δ/n) * μ.real (U n i) := by
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const
        ((measure_mono (B.dentro n hn i his)).trans_lt B.compacto.measure_lt_top)
        (fun z hz => by rw [Real.norm_eq_abs]; exact hv z hz)
    have ha' : (∫ z in U n i, a z ∂μ) = μ.real (U n i) * a (c n i) := by
      unfold a
      rw [integral_add (hi n hn i his continuous_const) (hi n hn i his D.continuous),
        setIntegral_const,smul_eq_mul,B.momento n hn i his,mul_add]
    have h₃ : |(∫ z in U n i, g z ∂μ) / μ.real (U n i) - a (c n i)| ≤ δ/n := by
      rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
      rw [integral_sub (hi n hn i his hg.continuous) (hi n hn i his ha),ha'] at h₂
      exact h₂
    unfold e
    rw [abs_mul,abs_of_pos hnp]
    have h₄ := abs_sub_le (g (c n i)) (a (c n i)) ((∫ z in U n i, g z ∂μ) / μ.real (U n i))
    rw [abs_sub_comm (a (c n i))] at h₄
    refine (mul_le_mul_of_nonneg_left (h₄.trans (add_le_add h₁ h₃)) hnp.le).trans ?_
    rw [mul_add,mul_div_cancel₀ _ hnp.ne']
    linarith
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : Set.Pairwise (↑(s n) : Set ι) (fun i j => Disjoint (U n i) (U n j)) := by
    exact fun i hi' j hj hne => Set.disjoint_left.mpr
      (fun {x} hx hx' => hne (B.unica n hn i hi' j hj x hx hx'))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs n hn),
    integral_finset_biUnion (s n) (B.medible n hn) hd
      (fun i his => hi n hn i his hg.continuous),← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i his => ?_
  have hp := B.positiva n hn i his
  unfold e
  rw [mul_left_comm,mul_sub (μ.real (U n i)),mul_div_cancel₀ _ hp.ne']


variable {M : ℕ → ι → Finset (ℝ × ℝ)} {S : Set (E × ℝ)}

/-- En la fibra del centro móvil se toman sólo intervalos completos. Los
extremos pueden estar en el borde de S, aunque el punto de base se mueva. -/
structure Fibras (s : ℕ → Finset ι) (c : ℕ → ι → E) (S : Set (E × ℝ))
    (M : ℕ → ι → Finset (ℝ × ℝ)) : Prop where
  familia : ∀ n, 0 < n → ∀ i ∈ s n, FamiliaMedia 0 1 n (M n i)
  longitud : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, ∀ j ∈ M n i, j.2 - j.1 = 1 / (n:ℝ)
  segmento : ∀ n, 0 < n → ∀ i ∈ s n, ∀ j ∈ M n i, ∀ t ∈ Set.Icc j.1 j.2, (c n i,t) ∈ S

/-- Segunda comparación. El error de la cuadratura sobre las fibras se integra
en el espacio producto. El diferencial se toma en (y,t) y no en (yₙ,t). -/
theorem fibras (B : Base μ P R s U c) (F : Fibras s c S M)
    {f : E × ℝ → ℝ} (hf : LipschitzOnWith K f S) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∑ i ∈ s n, μ.real (U n i) *
      ∑ j ∈ M n i, defectoMedio (fun t => f (c n i,t)) j.1 j.2) atTop (𝓝 0) := by
  let A := P ×ˢ Set.Icc (0:ℝ) 1
  let I (n : ℕ) := (s n).sigma (M n)
  let V (n : ℕ) (p : Σ _ : ι, ℝ × ℝ) := U n p.1 ×ˢ Set.Ioc p.2.1 p.2.2
  let e (n : ℕ) (p : Σ _ : ι, ℝ × ℝ) := (n:ℝ) *
    defectoMedio (fun t => f (c n p.1,t)) p.2.1 p.2.2 / (p.2.2 - p.2.1)
  have hV : Baldosas A I V := by
    constructor
    · intro n hn p hp
      obtain ⟨hi,_⟩ := mem_sigma.mp hp
      exact (B.medible n hn p.1 hi).prod measurableSet_Ioc
    · intro n hn p hp x hx
      obtain ⟨hi,hj⟩ := mem_sigma.mp hp
      obtain ⟨hl,_,hr,_⟩ := (F.familia n hn p.1 hi).1 _ hj
      exact ⟨B.dentro n hn p.1 hi hx.1,hl.trans hx.2.1.le,hx.2.2.trans hr⟩
    · rintro n hn ⟨i,j⟩ hp ⟨k,l⟩ hq x hx hy
      obtain ⟨hi,hj⟩ := mem_sigma.mp hp
      obtain ⟨hk,hl⟩ := mem_sigma.mp hq
      have h : i = k := B.unica n hn i hi k hk x.1 hx.1 hy.1
      subst k
      have h' : j = l := (F.familia n hn i hi).2 j hj l hl x.2 hx.2 hy.2
      rw [h']
  have ht : Tendsto (fun n => ∑ p ∈ I n, (μ.prod volume).real (V n p) * e n p)
      atTop (𝓝 0) := by
    refine limite (B.compacto.prod isCompact_Icc).measure_lt_top
      (zero_lt_one.trans_le B.radio) hV hf e ?_
    rintro n hn ⟨i,j⟩ hp x hx u D δ hδ he
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨_,hlr,_,hl⟩ := (F.familia n hn i hi).1 j hj
    have hseg := F.segmento n hn i hi j hj
    have hlen := F.longitud n hn i hi j hj
    have hcont : ContinuousOn (fun t => f (c n i,t)) (Set.Icc j.1 j.2) :=
      hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hseg t ht)
    have hfi : IntervalIntegrable (fun t => f (c n i,t)) volume j.1 j.2 :=
      ContinuousOn.intervalIntegrable_of_Icc hlr.le hcont
    have hp' : 0 < j.2 - j.1 := sub_pos.mpr hlr
    change |(n:ℝ) * defectoMedio (fun t => f (c n i,t)) j.1 j.2 / (j.2-j.1)| ≤ 4 * δ
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_pos hp']
    apply cotaAfinMedio (u:=u + D (c n i,0)) (d:=D (0,1)) hlr hl hfi hδ
    intro t hy
    have hd : ‖(c n i,t) - x‖ ≤ R/n := by
      rw [Prod.norm_def]
      refine max_le (B.diam n hn i hi _ hx.1 _ (B.centro n hn i hi)) ?_
      change ‖t-x.2‖ ≤ R/n
      rw [Real.norm_eq_abs]
      have hx' : x.2 ∈ Set.Ioc j.1 j.2 := hx.2
      have h₀ : |t - x.2| ≤ j.2 - j.1 := by
        rw [abs_le]; constructor <;> linarith only [hx'.1,hx'.2,hy.1,hy.2]
      rw [hlen] at h₀
      exact h₀.trans (div_le_div_of_nonneg_right B.radio (Nat.cast_nonneg n))
    have hlin : D (c n i,t) = D (c n i,0) + t * D (0,1) := by
      calc
        _ = D ((c n i,0) + t • (0,1)) := by
          apply congrArg D
          apply Prod.ext
          · change c n i = c n i + t • (0 : E)
            simp
          · change t = (0:ℝ) + t • (1:ℝ)
            simp
        _ = _ := by rw [map_add,map_smul,smul_eq_mul]
    have hw := he _ (hseg t hy) hd
    rw [hlin,← add_assoc] at hw
    rw [hlen,mul_one_div]
    exact hw
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold I
  rw [sum_sigma,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨_,hlr,_,_⟩ := (F.familia n hn i hi).1 j hj
  have hpos := sub_pos.mpr hlr
  unfold V e
  simp only [measureReal_prod_prod,Real.volume_real_Ioc_of_le hlr.le]
  rw [mul_assoc,mul_div_cancel₀ _ hpos.ne',mul_left_comm]


open ReinasFibras.Fibra (familia celdas largo errorExacto)
open ReinasEnergia (medio)

/-- Apéndice D, regla centrada en coordenadas de la descomposición W × ℝ.
Con μ(Uₙᵢ) = n⁻ᵈ, d = dim W, el peso de cada punto es n⁻⁽ᵈ⁺¹⁾.
Las fibras vacías se representan con l = r. -/
theorem mallaPorFibras (B : Base μ P R s U c)
    {f : E × ℝ → ℝ} (hf : LipschitzOnWith K f S)
    {L : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith L g)
    (hs : ∀ n, 0 < n → ∀ x, x ∉ ⋃ i ∈ s n, U n i → g x = 0)
    {l r : ℕ → ι → ℕ}
    (hI : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, l n i ≤ r n i ∧ r n i ≤ n ∧
      g (c n i) = (∫ t in (l n i:ℝ)/n..(r n i:ℝ)/n, f (c n i,t)) ∧
      (∀ t ∈ Set.Icc ((l n i:ℝ)/n) ((r n i:ℝ)/n), l n i < r n i → (c n i,t) ∈ S)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((∑ i ∈ s n, μ.real (U n i) *
      (1 / (n:ℝ) * ∑ k : Fin n with k.val ∈ Ico (l n i) (r n i), f (c n i,medio k))) -
        ∫ y, g y ∂μ)) atTop (𝓝 0) := by
  let A (n : ℕ) (i : ι) := univ.filter (fun k : Fin n => k.val ∈ Ico (l n i) (r n i))
  let M (n : ℕ) (i : ι) := celdas (A n i)
  have hA (n : ℕ) (i : ι) (k : Fin n) : k ∈ A n i ↔ k.val ∈ Ico (l n i) (r n i) :=
    by simp [A]
  have hF : Fibras s c S M := by
    constructor
    · exact fun n _ i _ => familia (A n i)
    · intro n hn i hi p hp
      obtain ⟨k,_,rfl⟩ := mem_image.mp hp
      rw [eq_div_iff (by positivity : (n:ℝ) ≠ 0),mul_comm]
      exact (largo k).2
    · intro n hn i hi p hp t ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      obtain ⟨hl,hr⟩ := mem_Ico.mp ((hA n i k).mp hk)
      refine (hI n hn i hi).2.2.2 t ?_ (hl.trans_lt hr)
      refine Set.Icc_subset_Icc ?_ ?_ ht
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg n)
      · exact div_le_div_of_nonneg_right
          (show (k.val:ℝ) + 1 ≤ r n i by exact_mod_cast hr) (Nat.cast_nonneg n)
  have ht := (fibras B hF hf).add (base B hg hs)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_add,← add_sub_assoc,← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hr,hg',_⟩ := hI n hn i hi
  have hfi (p : ℝ × ℝ) (hp : p ∈ celdas (A n i)) :
      IntervalIntegrable (fun t => f (c n i,t)) volume p.1 p.2 := by
    have hlr := ((hF.familia n hn i hi).1 p hp).2.1
    exact ContinuousOn.intervalIntegrable_of_Icc hlr.le
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hF.segmento n hn i hi p hp t ht))
  have he := errorExacto hn hl hr (hA n i) hfi
  unfold ReinasFibras.Fibra.error at he
  have he' := mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) he
  rw [← mul_add,hg']
  unfold M
  rw [he',sub_add_cancel]


/-- La integral de la fibra es Lipschitz si los extremos se mueven a velocidad
acotada. La prolongación truncada se usa sólo para comparar intervalos
distintos y coincide con f sobre cada segmento no vacío. -/
theorem lipFibra {f : E × ℝ → ℝ} (hf : LipschitzOnWith K f S)
    {C L : ℝ≥0} (hC : ∀ p ∈ S, |f p| ≤ C)
    {a b : E → ℝ} (ha : LipschitzWith L a) (hb : LipschitzWith L b)
    (hab : ∀ y, a y ≤ b y ∧ b y - a y ≤ 1)
    (hS : ∀ y, a y < b y → ∀ t ∈ Set.Icc (a y) (b y), (y,t) ∈ S) :
    LipschitzWith (K + 2*C*L) (fun y => ∫ t in a y..b y, f (y,t)) := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  let H (p : E × ℝ) := max (min (g p) (C:ℝ)) (-(C:ℝ))
  have hH : LipschitzWith K H := (hg.min_const _).max_const _
  have bounded (p : E × ℝ) : ‖H p‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_right _ _,max_le (min_le_right _ _) (neg_le_self C.2)⟩
  have hi (y : E) (u v : ℝ) : IntervalIntegrable (fun t => H (y,t)) volume u v :=
    (hH.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  have hI (y : E) : (∫ t in a y..b y, f (y,t)) = ∫ t in a y..b y, H (y,t) := by
    rcases (hab y).1.eq_or_lt with h|h
    · simp [h]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h.le]
    intro t ht
    have hm := hS y h t ht
    obtain ⟨hl,hu⟩ := abs_le.mp (hC _ hm)
    change f (y,t) = max (min (g (y,t)) (C:ℝ)) (-(C:ℝ))
    rw [← he hm,min_eq_left hu,max_eq_left hl]
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq,hI,hI]
  have hdiff : |(∫ t in a y..b y, H (y,t)) - ∫ t in a y..b y, H (z,t)| ≤
      K * dist y z := by
    rw [← intervalIntegral.integral_sub (hi y _ _) (hi z _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(K:ℝ) * dist y z) ?_).trans ?_
    · intro t _
      rw [← dist_eq_norm]
      simpa only [Prod.dist_eq,dist_self,
        max_eq_left dist_nonneg] using hH.dist_le_mul (y,t) (z,t)
    · rw [abs_of_nonneg (sub_nonneg.mpr (hab y).1)]
      exact mul_le_of_le_one_right (by positivity) (hab y).2
  have hends (u v : ℝ) (h : dist u v ≤ L * dist y z) :
      |∫ t in u..v, H (z,t)| ≤ (C:ℝ) * (L * dist y z) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => bounded (z,t))).trans ?_
    rw [abs_sub_comm,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left h C.2
  have hh := intervalIntegral.integral_add_adjacent_intervals (hi z (a y) (a z))
    (hi z (a z) (b z))
  have hk := intervalIntegral.integral_add_adjacent_intervals (hi z (a y) (b z))
    (hi z (b z) (b y))
  have hleft := hends _ _ (ha.dist_le_mul y z)
  have hright := hends _ _ (by rw [dist_comm]; exact hb.dist_le_mul y z :
    dist (b z) (b y) ≤ L * dist y z)
  push_cast
  rw [abs_le]
  rw [abs_le] at hdiff hleft hright
  constructor <;> linarith only [hdiff.1,hdiff.2,hleft.1,hleft.2,hright.1,hright.2,hh,hk]


/-- Lema de la malla centrada una vez dadas las baldosas de la red de la
base y los dos extremos de cada fibra. No se presupone una tasa de cuadratura
ni una función derivable en los centros. -/
theorem reglaCentrada (B : Base μ P R s U c) {d : ℕ}
    (hvol : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, μ.real (U n i) = 1 / (n:ℝ)^d)
    {f : E × ℝ → ℝ} (hf : LipschitzOnWith K f S)
    {C L : ℝ≥0} (hC : ∀ p ∈ S, |f p| ≤ C)
    {a b : E → ℝ} (ha : LipschitzWith L a) (hb : LipschitzWith L b)
    (hab : ∀ y, a y ≤ b y ∧ b y - a y ≤ 1)
    (hS : ∀ y, a y < b y → ∀ t ∈ Set.Icc (a y) (b y), (y,t) ∈ S)
    (hs : ∀ n, 0 < n → ∀ x, x ∉ ⋃ i ∈ s n, U n i → a x = b x)
    {l r : ℕ → ι → ℕ}
    (hI : ∀ n : ℕ, 0 < n → ∀ i ∈ s n, l n i ≤ r n i ∧ r n i ≤ n ∧
      a (c n i) = (l n i:ℝ)/n ∧ b (c n i) = (r n i:ℝ)/n) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((1 / (n:ℝ)^(d+1)) *
      (∑ i ∈ s n, ∑ k : Fin n with k.val ∈ Ico (l n i) (r n i), f (c n i,medio k)) -
        ∫ y, (∫ t in a y..b y, f (y,t)) ∂μ)) atTop (𝓝 0) := by
  have hg := lipFibra hf hC ha hb hab hS
  have hs' (n : ℕ) (hn : 0 < n) (x : E) (hx : x ∉ ⋃ i ∈ s n, U n i) :
      (∫ t in a x..b x, f (x,t)) = 0 := by rw [hs n hn x hx,intervalIntegral.integral_same]
  refine (mallaPorFibras B hf hg hs' (l:=l) (r:=r) ?_).congr' ?_
  · intro n hn i hi
    obtain ⟨hl,hr,ha',hb'⟩ := hI n hn i hi
    refine ⟨hl,hr,by rw [ha',hb'],?_⟩
    intro t ht hlt
    apply hS
    · rw [ha',hb']
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by positivity)
    · rw [ha',hb']; exact ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_sum]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    rw [hvol n hn i hi,pow_succ,← mul_assoc,div_mul_div_comm,one_mul]


end
end ReinasC2Articulo.Centrada
