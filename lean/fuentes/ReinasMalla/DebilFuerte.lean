import ReinasMalla.Potencias
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # De la regularidad contra cada vector a la regularidad en norma. Demostrado.

Análisis general, sin nada físico. Acotación uniforme sobre los cocientes incrementales, representación de Riesz
para la derivada débil, inducción en el orden y primitiva de una función continua con valores vectoriales. -/
namespace ReinasMalla
open Set ReinasTaylor ReinasGanancia
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- La pendiente relativa al intervalo es la derivada usual relativa al intervalo. -/
theorem df_pend {a b x d : ℝ} {f : ℝ → ℝ} (h : Pend a b f x d) : HasDerivWithinAt f d (Icc a b) x := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hy⟩ := h ε hε
  filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.closedBall_mem_nhds x hδ)] with y hy'
  have := hy y hy'.1 (by simpa [Real.dist_eq] using hy'.2)
  simpa [Real.norm_eq_abs,mul_comm] using this

theorem df_unica {a b x d e : ℝ} {f : ℝ → ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (h : HasDerivWithinAt f d (Icc a b) x) (h' : HasDerivWithinAt f e (Icc a b) x) : d = e :=
  (uniqueDiffOn_Icc hab x hx).eq_deriv _ h h'

/-- Lipschitz contra cada vector implica Lipschitz en norma. -/
theorem df_lip [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (h : ∀ u : E, ∃ B, Lip a b B fun x => innerₗ E (f x) u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f y - f x‖ ≤ K * |y-x| := by
  let ι := {q : ℝ × ℝ // q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ q.1 ≠ q.2}
  let T : ι → E →L[ℝ] ℝ := fun q => innerSL ℝ ((|q.1.2-q.1.1|)⁻¹ • (f q.1.2 - f q.1.1))
  have hT : ∀ u : E, ∃ C, ∀ q, ‖T q u‖ ≤ C := by
    intro u
    obtain ⟨B,hB⟩ := h u
    refine ⟨B,fun q => ?_⟩
    have hp : 0 < |q.1.2-q.1.1| := abs_pos.mpr (sub_ne_zero.mpr q.2.2.2.symm)
    have h1 := hB q.1.1 q.2.1 q.1.2 q.2.2.1
    simp only [innerₗ_apply] at h1
    simp only [T,innerSL_apply,real_inner_smul_left,inner_sub_left,Real.norm_eq_abs,abs_mul,abs_inv,abs_abs]
    rw [inv_mul_le_iff₀ hp,mul_comm]
    exact h1
  obtain ⟨C,hC⟩ := banach_steinhaus hT
  refine ⟨max C 0,le_max_right _ _,fun x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have h1 := hC ⟨(x,y),hx,hy,hne⟩
    simp only [T,innerSL_apply_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_abs] at h1
    rw [inv_mul_le_iff₀ hp,mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

/-- La pendiente de una función lipschitziana está acotada por su constante. -/
theorem df_cotaPend {a b x d K : ℝ} {f : ℝ → ℝ} (hab : a < b) (hx : x ∈ Icc a b) (h : Pend a b f x d)
    (hK : ∀ y ∈ Icc a b, |f y - f x| ≤ K * |y-x|) : |d| ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,hy⟩ := h ε hε
  obtain ⟨y,hyI,hyx,hyδ⟩ : ∃ y ∈ Icc a b, y ≠ x ∧ |y-x| ≤ δ := by
    rcases lt_or_ge x b with hb | hb
    · refine ⟨min b (x+δ),⟨le_min hab.le (by linarith [hx.1]),min_le_left _ _⟩,?_,?_⟩
      · exact (lt_min hb (by linarith)).ne'
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_min hx.2 (by linarith)))]
        linarith [min_le_right b (x+δ)]
    · have hax : a < x := hab.trans_le hb
      refine ⟨max a (x-δ),⟨le_max_left _ _,max_le hab.le (by linarith [hx.2])⟩,?_,?_⟩
      · exact (max_lt hax (by linarith)).ne
      · rw [abs_of_nonpos (sub_nonpos.mpr (max_le hx.1 (by linarith)))]
        linarith [le_max_right a (x-δ)]
  have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  have h1 := hy y hyI hyδ
  have h2 := hK y hyI
  have h3 : |d*(y-x)| ≤ (K+ε)*|y-x| := by
    have e : d*(y-x) = (f y - f x) - (f y - f x - d*(y-x)) := by ring
    rw [e]
    calc _ ≤ |f y - f x| + |f y - f x - d*(y-x)| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [abs_mul] at h3
  exact le_of_mul_le_mul_right h3 hp

/-- La derivada débil, escrita con un vector. -/
theorem df_derivada [CompleteSpace E] {a b K : ℝ} {f : ℝ → E} (hab : a < b)
    (hK : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f y - f x‖ ≤ K * |y-x|) {g : E → ℝ → ℝ}
    (hg : ∀ u, Deriva a b (fun x => innerₗ E (f x) u) (g u)) :
    ∃ f' : ℝ → E, ∀ x ∈ Icc a b, ∀ u, innerₗ E (f' x) u = g u x := by
  have hx : ∀ x : ℝ, ∃ w : E, x ∈ Icc a b → ∀ u, innerₗ E w u = g u x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · have hd (u : E) := df_pend (hg u x hx)
      let L : E →ₗ[ℝ] ℝ :=
        { toFun := fun u => g u x
          map_add' := fun u v => df_unica hab hx (hd (u+v)) (by
            simpa only [map_add] using (hd u).add (hd v))
          map_smul' := fun c u => df_unica hab hx (hd (c•u)) (by
            simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hd u).const_mul c) }
      have hL (u : E) : ‖L u‖ ≤ K * ‖u‖ := by
        refine df_cotaPend hab hx (hg u x hx) fun y hy => ?_
        simp only [innerₗ_apply]
        rw [← inner_sub_left]
        calc _ ≤ ‖f y - f x‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (K*|y-x|)*‖u‖ := mul_le_mul_of_nonneg_right (hK x hx y hy) (norm_nonneg _)
          _ = _ := by ring
      refine ⟨(InnerProductSpace.toDual ℝ E).symm (L.mkContinuous K hL),fun _ u => ?_⟩
      rw [innerₗ_apply,InnerProductSpace.toDual_symm_apply]
      rfl
    · exact ⟨0,fun h => absurd h hx⟩
  choose f' hf using hx
  exact ⟨f',fun x h u => hf x h u⟩

/-- La primitiva de una función C^p con valores vectoriales es C^(p+1). -/
theorem df_primitiva [CompleteSpace E] {p : ℕ} {g : ℝ → E} (hg : ContDiff ℝ (p:ℕ∞) g) (a : ℝ) (c : E) :
    ContDiff ℝ ((p+1:ℕ):ℕ∞) (fun x => c + ∫ t in a..x, g t) ∧
      ∀ x, HasDerivAt (fun x => c + ∫ t in a..x, g t) (g x) x := by
  have hc := hg.continuous
  have hd (x : ℝ) : HasDerivAt (fun x => c + ∫ t in a..x, g t) (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add c
  refine ⟨?_,hd⟩
  have e : (((p+1:ℕ):ℕ∞) : WithTop ℕ∞) = ((p:ℕ∞) : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [e,contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
  rwa [show deriv (fun x => c + ∫ t in a..x, g t) = g from funext fun x => (hd x).deriv]

theorem df_paso [CompleteSpace E] {a b : ℝ} (hab : a < b) (p : ℕ) :
    ∀ f : ℝ → E, (∀ u : E, Reg a b p fun x => innerₗ E (f x) u) →
      ∃ g : ℝ → E, ContDiff ℝ (p:ℕ∞) g ∧ ∀ x ∈ Icc a b, f x = g x := by
  induction p with
  | zero =>
    intro f hf
    obtain ⟨K,hK0,hK⟩ := df_lip fun u => (hf u).imp fun B hB => hB.2.2
    refine ⟨IccExtend hab.le ((Icc a b).restrict f),?_,fun x hx => ?_⟩
    · have : Continuous ((Icc a b).restrict f) := by
        refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
        rw [dist_eq_norm,Real.coe_toNNReal _ hK0,dist_comm x y]
        rw [norm_sub_rev,Subtype.dist_eq,Real.dist_eq]
        exact (norm_sub_rev _ _).trans_le (by simpa [abs_sub_comm] using hK y y.2 x x.2)
      have h0 : ContDiff ℝ 0 (IccExtend hab.le ((Icc a b).restrict f)) := contDiff_zero.mpr this.Icc_extend'
      exact_mod_cast h0
    · rw [IccExtend_of_mem hab.le _ hx]; rfl
  | succ p ih =>
    intro f hf
    choose B hB using hf
    obtain ⟨K,hK0,hK⟩ := df_lip fun u => ⟨B u,(hB u).1.2.2⟩
    choose g hg hs using fun u => (hB u).2
    obtain ⟨f',hf'⟩ := df_derivada hab hK hg
    obtain ⟨g',hg',he⟩ := ih f' fun u =>
      regIgual ⟨B u,hs u⟩ fun x hx => hf' x hx u
    obtain ⟨h1,h2⟩ := df_primitiva hg' a (f a)
    refine ⟨_,h1,fun x hx => ?_⟩
    refine ext_inner_right ℝ fun u => ?_
    have hd : ∀ y ∈ Icc a b, HasDerivWithinAt
        (fun y => (inner (f y) u - inner (f a + ∫ t in a..y, g' t) u : ℝ)) 0 (Icc a b) y := by
      intro y hy
      have e1 := df_pend (hg u y hy)
      simp only [innerₗ_apply] at e1
      have e2 := ((h2 y).inner ℝ (hasDerivAt_const y u)).hasDerivWithinAt (s := Icc a b)
      have e3 := e1.sub e2
      have e4 : g u y = inner (g' y) u := by rw [← hf' y hy u,innerₗ_apply,he y hy]
      simpa [e4] using e3
    have hc := constant_of_has_deriv_right_zero (fun y hy => (hd y hy).continuousWithinAt)
      (fun y hy => ((hd y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hy))) x hx
    simp only [intervalIntegral.integral_same,add_zero,sub_self] at hc
    exact sub_eq_zero.mp hc

theorem leyDebilFuerte : LeyDebilFuerte := by
  intro E _ _ _ a b p f hab h
  exact df_paso hab p f h

end
end ReinasMalla
#print axioms ReinasMalla.leyDebilFuerte
