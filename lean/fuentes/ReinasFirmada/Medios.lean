import ReinasRefina.Acopla
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ReinasFirmada
open Finset Filter Topology MeasureTheory ReinasTaylor
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {a b B l r : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- El intervalo de cada celda es semiabierto para no duplicar extremos.
Se permiten huecos, extremos móviles y las dos longitudes físicas. -/
def FamiliaMedia (a b : ℝ) (n : ℕ) (M : Finset (ℝ × ℝ)) : Prop :=
  (∀ i ∈ M, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b ∧ (n:ℝ)*(i.2-i.1) ≤ 2) ∧
  ∀ i ∈ M, ∀ j ∈ M, ∀ t, t ∈ Set.Ioc i.1 i.2 → t ∈ Set.Ioc j.1 j.2 → i = j

def defectoMedio (f : ℝ → ℝ) (l r : ℝ) :=
  (r-l) * f ((l+r)/2) - ∫ t in l..r, f t

def escalaMedio (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) :=
  (n:ℝ) * |defectoMedio f l r| / (r-l)

def escalones (f : ℝ → ℝ) (n : ℕ) (M : Finset (ℝ × ℝ)) (x : ℝ) :=
  ∑ i ∈ M, (Set.Ioc i.1 i.2).indicator (fun _ => escalaMedio f n i.1 i.2) x

theorem medioAfin (l r u d : ℝ) :
    (∫ t in l..r, u + t*d) = (r-l)*(u+((l+r)/2)*d) := by
  have hi : IntervalIntegrable (fun t : ℝ => t*d) volume l r :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id,smul_eq_mul]
  ring

/-- Se resta la misma función afín al valor central y a su integral. -/
theorem cotaAfinMedio (hl : l < r) (hn : (n:ℝ)*(r-l) ≤ 2)
    (hi : IntervalIntegrable f volume l r) {u d ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ t ∈ Set.Icc l r, |f t - (u+t*d)| ≤ ε*(r-l)) :
    escalaMedio f n l r ≤ 4*ε := by
  let g := fun t : ℝ => u + t*d
  have hg : IntervalIntegrable g volume l r :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have hd := sub_pos.mpr hl
  have h₁ := h ((l+r)/2) ⟨by linarith,by linarith⟩
  have h₂ : |∫ t in l..r, f t - g t| ≤ ε*(r-l)*(r-l) := by
    have hh : ∀ t ∈ Set.uIoc l r, ‖f t - g t‖ ≤ ε*(r-l) := by
      rw [Set.uIoc_of_le hl.le]
      intro t ht
      rw [Real.norm_eq_abs]
      exact h t ⟨ht.1.le,ht.2⟩
    simpa only [Real.norm_eq_abs,abs_of_pos hd] using
      intervalIntegral.norm_integral_le_of_norm_le_const hh
  have eq : defectoMedio f l r =
      (r-l)*(f ((l+r)/2) - g ((l+r)/2)) - ∫ t in l..r, f t - g t := by
    rw [defectoMedio,intervalIntegral.integral_sub hi hg]
    unfold g
    rw [medioAfin]
    ring
  have hu : |defectoMedio f l r| ≤ 2*ε*(r-l)*(r-l) := by
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hd.le) h₂).trans_eq (by ring)
  rw [escalaMedio,div_le_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)).trans ?_
  have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*ε*(r-l) by positivity)
  linarith only [hh]

theorem escalonUnico {M : Finset (ℝ × ℝ)} (h : FamiliaMedia a b n M)
    (f : ℝ → ℝ) (x : ℝ) :
    escalones f n M x = 0 ∨ ∃ i ∈ M, x ∈ Set.Ioc i.1 i.2 ∧
      escalones f n M x = escalaMedio f n i.1 i.2 := by
  by_cases he : ∃ i ∈ M, x ∈ Set.Ioc i.1 i.2
  · obtain ⟨i,hi,hx⟩ := he
    right
    refine ⟨i,hi,hx,?_⟩
    rw [escalones,sum_eq_single_of_mem i hi,Set.indicator_of_mem hx]
    intro j hj hn
    exact Set.indicator_of_not_mem (fun hxj => hn (h.2 j hj i hi x hxj hx)) _
  · left
    exact sum_eq_zero fun i hi => Set.indicator_of_not_mem (fun hx => he ⟨i,hi,hx⟩) _

theorem integrableEscalones (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) (M : Finset (ℝ × ℝ)) :
    Integrable (escalones f n M) (volume.restrict (Set.Icc a b)) :=
  integrable_finset_sum M (fun i _ => (integrable_const _).indicator measurableSet_Ioc)

theorem integralEscalones {M : Finset (ℝ × ℝ)} (h : FamiliaMedia a b n M) (f : ℝ → ℝ) :
    (∫ x in Set.Icc a b, escalones f n M x) =
      (n:ℝ) * ∑ i ∈ M, |defectoMedio f i.1 i.2| := by
  have hi (i : ℝ × ℝ) (_ : i ∈ M) :
      Integrable ((Set.Ioc i.1 i.2).indicator (fun _ => escalaMedio f n i.1 i.2))
        (volume.restrict (Set.Icc a b)) :=
    (integrable_const _).indicator measurableSet_Ioc
  unfold escalones
  rw [integral_finset_sum M hi,mul_sum]
  refine sum_congr rfl ?_
  intro i he
  obtain ⟨hl,hlr,hr,_⟩ := h.1 i he
  have hs : Set.Ioc i.1 i.2 ⊆ Set.Icc a b :=
    fun _ hx => ⟨hl.trans hx.1.le,hx.2.trans hr⟩
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs,
    setIntegral_const,Real.volume_real_Ioc_of_le hlr.le,smul_eq_mul,escalaMedio,
    mul_div_cancel₀ _ (sub_pos.mpr hlr).ne']

theorem lipEnIntervalo (hf : Cero a b B f) :
    LipschitzOnWith ⟨B,hf.1⟩ f (Set.Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  exact hf.2.2 _ ht _ hs

theorem dominaEscalones {M : Finset (ℝ × ℝ)} (h : FamiliaMedia a b n M)
    (hf : Cero a b B f) (x : ℝ) : ‖escalones f n M x‖ ≤ 4*B := by
  have hb := hf.1
  rcases escalonUnico h f x with hz|⟨i,hi,hx,he⟩
  · rw [hz,norm_zero]; positivity
  obtain ⟨hl,hlr,hr,hn⟩ := h.1 i hi
  have ht : Set.Icc i.1 i.2 ⊆ Set.Icc a b := fun _ ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
  have hfint : IntervalIntegrable f volume i.1 i.2 :=
    ContinuousOn.intervalIntegrable_of_Icc hlr.le ((lipEnIntervalo hf).continuousOn.mono ht)
  have hp : 0 ≤ escalaMedio f n i.1 i.2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (sub_nonneg.mpr hlr.le)
  rw [he,Real.norm_eq_abs,abs_of_nonneg hp]
  apply cotaAfinMedio (u:=f i.1) (d:=0) hlr hn hfint hb
  intro t hy
  rw [mul_zero,add_zero]
  refine (hf.2.2 i.1 ⟨hl,hlr.le.trans hr⟩ _ (ht hy)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 _) hb

theorem limiteEscalones (M : ℕ → Finset (ℝ × ℝ)) (h : ∀ n, FamiliaMedia a b n (M n))
    (hf : Cero a b B f) (x : ℝ) (hd : DifferentiableWithinAt ℝ f (Set.Icc a b) x) :
    Tendsto (fun n => escalones f n (M n) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := derivWithin f (Set.Icc a b) x
  have hu : 0 < ε/8 := by positivity
  have ht : {t : ℝ | |f t - f x - (t-x)*d| ≤ (ε/8)*|t-x|} ∈ 𝓝[Set.Icc a b] x := by
    have hdv : HasDerivWithinAt f d (Set.Icc a b) x := hd.hasDerivWithinAt
    have e := (hasDerivWithinAt_iff_isLittleO.mp hdv).bound hu
    simp only [Real.norm_eq_abs,smul_eq_mul] at e
    exact e
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp ht
  have hs : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually (gt_mem_nhds hδ),eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases escalonUnico (h n) f x with hz|⟨i,hi,hx,he⟩
  · rw [hz,dist_self]; exact hε
  obtain ⟨hl,hlr,hr,hnr⟩ := (h n).1 i hi
  have hh : i.2-i.1 < δ := lt_of_le_of_lt ((le_div_iff₀ hn0).mpr
    ((mul_comm _ _).trans_le hnr)) hn
  have sub : Set.Icc i.1 i.2 ⊆ Set.Icc a b := fun _ hy => ⟨hl.trans hy.1,hy.2.trans hr⟩
  have hfint : IntervalIntegrable f volume i.1 i.2 :=
    ContinuousOn.intervalIntegrable_of_Icc hlr.le ((lipEnIntervalo hf).continuousOn.mono sub)
  have hp : 0 ≤ escalaMedio f n i.1 i.2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (sub_nonneg.mpr hlr.le)
  rw [he,Real.dist_eq,sub_zero,abs_of_nonneg hp]
  refine lt_of_le_of_lt (cotaAfinMedio (u:=f x-x*d) (d:=d) hlr hnr hfint hu.le ?_) (by linarith)
  intro t hy
  have hh₁ : |t-x| ≤ i.2-i.1 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hm : t ∈ Metric.ball x δ := by rw [Metric.mem_ball,Real.dist_eq]; exact hh₁.trans_lt hh
  have hv : |f t - f x - (t-x)*d| ≤ (ε/8)*|t-x| := hsmall ⟨hm,sub hy⟩
  rw [show f t - (f x - x*d + t*d) = f t - f x - (t-x)*d by ring]
  exact hv.trans (mul_le_mul_of_nonneg_left hh₁ hu.le)

/-- Para una función Lipschitz fija, la suma de módulos de los errores
centrados es o(1/n), incluso si se desplazan los extremos de la familia.
La aproximación afín se toma en un punto fijo y no en el centro móvil. -/
theorem limiteMedios (hf : Cero a b B f) (M : ℕ → Finset (ℝ × ℝ))
    (h : ∀ n, FamiliaMedia a b n (M n)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∑ i ∈ M n, |defectoMedio f i.1 i.2|) atTop (𝓝 0) := by
  have hd : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      Tendsto (fun n => escalones f n (M n) x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [(lipEnIntervalo hf).ae_differentiableWithinAt_real measurableSet_Icc] with x hx
    exact limiteEscalones M h hf x hx
  have ht := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict (Set.Icc a b)) (F:=fun n => escalones f n (M n))
    (f:=fun _ => (0:ℝ)) (fun _ => 4*B)
    (fun n => (integrableEscalones a b f n (M n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (dominaEscalones (h n) hf)) hd
  have e (n : ℕ) := integralEscalones (h n) f
  simp only [e,integral_zero] at ht
  exact ht

end
end ReinasFirmada
