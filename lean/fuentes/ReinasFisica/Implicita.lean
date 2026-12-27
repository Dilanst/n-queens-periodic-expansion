import ReinasNexos.Escala
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Dependencia holomorfa conjunta del punto fijo. La inversa local
se usa para probar analiticidad, sin encoger la bola de parámetros. -/
namespace ReinasFisica.Implicita
open Filter Metric Topology
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2000
set_option linter.unusedSectionVars false
variable {Z X : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ Z] [FiniteDimensional ℂ X]
    {G : Z × X → X} {z : Z} {x : X} {d : ℝ}

def Corta (G : Z × X → X) (z : Z) (d : ℝ) : Prop :=
  ∀ u v : X, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖G (z,u) - G (z,v)‖ ≤ 1/2 * ‖u-v‖

theorem unico (h : Corta G z d) {u v : X} (hu : ‖u‖ ≤ d) (hv : ‖v‖ ≤ d)
    (fu : G (z,u) = u) (fv : G (z,v) = v) : u = v := by
  have hc := h u v hu hv
  rw [fu,fv] at hc
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem existe (hd : 0 < d) (h0 : ‖G (z,0)‖ ≤ d/4) (h : Corta G z d) :
    ∃ v : X, ‖v‖ < d ∧ G (z,v) = v := by
  let F := fun u : X => G (z,u)
  let S := closedBall (0 : X) d
  have mem (v : X) : v ∈ S ↔ ‖v‖ ≤ d := by simp [S]
  have hz : (0:X) ∈ S := (mem _).mpr (by simpa using hd.le)
  have hh (u) (hu : u ∈ S) : ‖F u‖ < d := by
    have hl := h u 0 ((mem _).mp hu) ((mem _).mp hz)
    rw [sub_zero] at hl
    have hv := norm_add_le (G (z,u) - G (z,0)) (G (z,0))
    rw [sub_add_cancel] at hv
    unfold F
    linarith only [hd,h0,hl,hv,(mem _).mp hu]
  have hm : Set.MapsTo F S S := fun u hu => (mem _).mpr (hh u hu).le
  have hc : ContractingWith (1/2) (hm.restrict F S S) := by
    refine ⟨one_half_lt_one,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (F u.val) (F v.val) ≤ ((1/2 : NNReal) : ℝ) * dist u.val v.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      h u v ((mem _).mp u.property) ((mem _).mp v.property)
  obtain ⟨v,hv,hf,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete S from isClosed_closedBall.isComplete) hm hc hz (edist_ne_top _ _)
  have he : F v = v := hf
  exact ⟨v,by simpa only [he] using hh v hv,he⟩

def junta (G : Z × X → X) (p : Z × X) := (p.1,p.2-G p)

theorem inversa (hg : AnalyticAt ℂ G (z,x)) (h : Corta G z d) (hx : ‖x‖ < d) :
    ∃ e : (Z × X) ≃L[ℂ] (Z × X), fderiv ℂ (junta G) (z,x) = e := by
  let A := fderiv ℂ G (z,x)
  let I : X →L[ℂ] Z × X := ContinuousLinearMap.inr ℂ Z X
  have hi : HasFDerivAt (fun v : X => (z,v)) I x :=
    (hasFDerivAt_const (𝕜:=ℂ) z x).prodMk (hasFDerivAt_id x)
  have hg' : HasFDerivAt G A (z,x) := hg.differentiableAt.hasFDerivAt
  have hc : ‖A.comp I‖ ≤ (1/2:ℝ) := by
    have hv : HasFDerivAt (fun v => G (z,v)) (A.comp I) x := hg'.comp x hi
    apply hv.le_of_lip' (by norm_num)
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
    exact h y x (le_of_lt hy) hx.le
  let L := (ContinuousLinearMap.fst ℂ Z X).prod ((ContinuousLinearMap.snd ℂ Z X) - A)
  have hl : HasFDerivAt (junta G) L (z,x) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hg')
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,v⟩ he
    have hu : u = 0 := congrArg Prod.fst he
    subst u
    have hv : v - A (0,v) = 0 := congrArg Prod.snd he
    have hn := (A.comp I).le_of_opNorm_le hc v
    change ‖A (0,v)‖ ≤ 1/2 * ‖v‖ at hn
    rw [← sub_eq_zero.mp hv] at hn
    exact Prod.ext rfl (norm_le_zero_iff.mp (by change ‖v‖ ≤ 0; linarith))
  let e := LinearEquiv.ofBijective L.toLinearMap
    ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩
  exact ⟨e.toContinuousLinearEquiv,hl.fderiv⟩

theorem localmente (hg : AnalyticAt ℂ G (z,x)) (h : Corta G z d)
    (hx : ‖x‖ < d) (hf : G (z,x) = x) :
    ∃ f : Z → X, AnalyticAt ℂ f z ∧ ∀ᶠ y in 𝓝 z, ‖f y‖ < d ∧ G (y,f y) = f y := by
  have hj : AnalyticAt ℂ (junta G) (z,x) :=
    (ContinuousLinearMap.fst ℂ Z X).analyticAt _ |>.prod
      (((ContinuousLinearMap.snd ℂ Z X).analyticAt _).sub hg)
  obtain ⟨e,he⟩ := inversa hg h hx
  have hs : HasStrictFDerivAt (junta G) (e : (Z × X) →L[ℂ] (Z × X)) (z,x) :=
    he ▸ hj.hasStrictFDerivAt
  let p := hs.toPartialHomeomorph (junta G)
  have hu : (z,x) ∈ p.source := hs.mem_toPartialHomeomorph_source
  have ha := p.analyticAt_symm' hu hj he
  have hz : p (z,x) = (z,0) := Prod.ext rfl (sub_eq_zero.mpr hf.symm)
  rw [hz] at ha
  let a : Z → Z × X := fun y => (y,0)
  have ht : AnalyticAt ℂ a z := analyticAt_id.prod analyticAt_const
  have hv : AnalyticAt ℂ (fun y => p.symm (a y)) z := by
    have hpa : AnalyticAt ℂ p.symm (a z) := ha
    exact hpa.comp ht
  let f := fun y => (p.symm (a y)).2
  have hm : AnalyticAt ℂ f z := ((ContinuousLinearMap.snd ℂ Z X).analyticAt _).comp hv
  have hfo : f z = x := by
    change (p.symm (z,0)).2 = x
    rw [← hz,p.left_inv hu]
  refine ⟨f,hm,?_⟩
  have hyv : a z ∈ p.target := by change (z,0) ∈ _; rw [← hz]; exact p.map_source hu
  have hfv : ‖f z‖ < d := by rw [hfo]; exact hx
  filter_upwards [ht.continuousAt.eventually (p.open_target.mem_nhds hyv),
    hm.continuousAt.norm.eventually (gt_mem_nhds hfv)] with y hy hw
  have hy' : junta G (p.symm (a y)) = a y := p.right_inv hy
  have h₁ : (p.symm (a y)).1 = y := congrArg Prod.fst hy'
  have h₂ : (p.symm (a y)).2 - G (p.symm (a y)) = 0 := congrArg Prod.snd hy'
  refine ⟨hw,?_⟩
  change G (y,(p.symm (a y)).2) = _
  conv_lhs => arg 1; arg 1; rw [← h₁]
  exact (sub_eq_zero.mp h₂).symm

theorem seleccion {V : Set Z} (hv : IsOpen V) (hd : 0 < d)
    (hg : ∀ z ∈ V, ∀ x, ‖x‖ < d → AnalyticAt ℂ G (z,x))
    (h0 : ∀ z ∈ V, ‖G (z,0)‖ ≤ d/4) (h : ∀ z ∈ V, Corta G z d) :
    ∃ f : Z → X, AnalyticOnNhd ℂ f V ∧ ∀ z ∈ V, ‖f z‖ < d ∧ G (z,f z) = f z := by
  classical
  have hex (z : Z) : ∃ v : X, z ∈ V → ‖v‖ < d ∧ G (z,v) = v := by
    by_cases hz : z ∈ V
    · obtain ⟨v,ht⟩ := existe hd (h0 z hz) (h z hz)
      exact ⟨v,fun _ => ht⟩
    exact ⟨0,fun hh => False.elim (hz hh)⟩
  choose f hf using hex
  refine ⟨f,?_,hf⟩
  intro z hz
  obtain ⟨u,hu,hg'⟩ := localmente (hg _ hz _ (hf z hz).1) (h z hz)
    (hf z hz).1 (hf z hz).2
  apply hu.congr
  filter_upwards [hv.mem_nhds hz,hg'] with y hy hy'
  exact unico (h y hy) hy'.1.le (hf y hy).1.le hy'.2 (hf y hy).2

end
end ReinasFisica.Implicita
