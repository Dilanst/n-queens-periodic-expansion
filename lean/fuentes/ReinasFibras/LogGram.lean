import ReinasFirmada.Catalogo
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Logaritmo holomorfo sobre la unión de los discos de continuación.
Una sola subdivisión radial funciona en todos los discos. Sólo se impone
el corte principal a los cocientes entre puntos consecutivos. -/
namespace ReinasFibras.Tubo
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasDoble.Equilibrio
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

variable {A r : ℝ} {n s : ℕ} {U : Atomos} {L R C : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ}


def tubo (r : ℝ) : Set ℂ :=
  {z | ∃ u ∈ Set.Icc (0:ℝ) 1, z ∈ Metric.closedBall (u:ℂ) (4*r)}

theorem compacto (r : ℝ) : IsCompact (tubo r) := by
  let f : ℝ × ℂ → ℂ := fun p => p.1 + p.2
  have h : tubo r = f '' (Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) (4*r)) := by
    ext z
    constructor
    · rintro ⟨u,hu,hz⟩
      refine ⟨(u,z-u),⟨hu,?_⟩,add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    · rintro ⟨⟨u,y⟩,⟨hu,hy⟩,rfl⟩
      refine ⟨u,hu,?_⟩
      simpa [f,Metric.mem_closedBall,dist_eq_norm] using hy
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (by unfold f; fun_prop)

theorem radial (r : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Set.MapsTo (fun z : ℂ => (u:ℂ)*z) (tubo r) (tubo r) := by
  rintro z ⟨v,hv,hz⟩
  refine ⟨u*v,⟨mul_nonneg hu.1 hv.1,mul_le_one₀ hu.2 hv.1 hv.2⟩,?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_mul,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg hu.2).trans (Metric.mem_closedBall.mp hz)

theorem cocientes {f : ℂ → ℂ} (hf : ContinuousOn f (tubo r))
    (hn : ∀ z ∈ tubo r, f z ≠ 0) :
    ∃ N : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t N = 1 ∧
      (∀ k ≤ N, t k ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ k < N, ∀ z ∈ tubo r, f ((t (k+1):ℂ)*z) / f ((t k:ℂ)*z) ∈ Complex.slitPlane := by
  let S := Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ tubo r)
  let q : ℝ × ℝ × ℂ → ℂ := fun p => f (p.1*p.2.2) / f (p.2.1*p.2.2)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (compacto r))
  have hq : ContinuousOn q S := by
    refine ContinuousOn.div ?_ ?_ (fun p hp => hn _ (radial r hp.2.1 hp.2.2))
    · exact hf.comp (f:=fun p : ℝ × ℝ × ℂ => (p.1:ℂ)*p.2.2)
        (by fun_prop) fun _ hp => radial r hp.1 hp.2.2
    · exact hf.comp (f:=fun p : ℝ × ℝ × ℂ => (p.2.1:ℂ)*p.2.2)
        (by fun_prop) fun _ hp => radial r hp.2.1 hp.2.2
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hq) 1 one_pos
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let t : ℕ → ℝ := fun k => k / (m + 1 : ℝ)
  have ht (k : ℕ) (hk : k ≤ m+1) : t k ∈ Set.Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  refine ⟨m+1,t,by simp [t],by simp [t,div_self (by positivity : (m:ℝ)+1 ≠ 0)],ht,?_⟩
  intro k hk z hz
  have hx : dist (t (k+1)) (t k) < δ := by
    rw [Real.dist_eq]
    have he : t (k+1) - t k = 1/(m+1:ℝ) := by unfold t; push_cast; ring
    rwa [he,abs_of_pos (by positivity)]
  have hd := h (t (k+1),t k,z) ⟨ht _ hk,ht _ hk.le,hz⟩ (t k,t k,z)
    ⟨ht _ hk.le,ht _ hk.le,hz⟩ (by rw [Prod.dist_eq]; exact max_lt hx (by simpa using hδ))
  have hne := hn _ (radial r (ht _ hk.le) hz)
  change dist (f ((t (k+1):ℂ)*z) / f ((t k:ℂ)*z)) (f ((t k:ℂ)*z) / f ((t k:ℂ)*z)) < 1 at hd
  rw [div_self hne,dist_eq_norm] at hd
  simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hd

theorem logRadial {f : ℂ → ℂ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (tubo r))
    (hn : ∀ z ∈ tubo r, f z ≠ 0) (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (tubo r) ∧
      (∀ z ∈ tubo r, Complex.exp (g z) = f z) ∧
      g =ᶠ[𝓝 0] (fun z => Complex.log (f z)) ∧
      ((∀ t ∈ Set.Icc (0:ℝ) 1, conj (f t) = f t) →
        g 1 = (Real.log ‖f 1‖ : ℂ)) := by
  obtain ⟨N,t,ht₀,ht₁,ht,hq⟩ := cocientes hf.continuousOn hn
  let a := fun k : ℕ => fun z : ℂ => f ((t k:ℂ)*z)
  let q := fun k : ℕ => fun z : ℂ => a (k+1) z / a k z
  let g := fun z => ∑ k ∈ range N, Complex.log (q k z)
  have ha (k : ℕ) (hk : k ≤ N) : DifferentiableOn ℂ (a k) (tubo r) :=
    hf.comp (f:=fun z : ℂ => (t k:ℂ)*z) (by fun_prop) (radial r (ht k hk))
  have hv (k : ℕ) (hk : k ≤ N) (z : ℂ) (hz : z ∈ tubo r) : a k z ≠ 0 :=
    hn _ (radial r (ht k hk) hz)
  have hg : DifferentiableOn ℂ g (tubo r) := by
    refine DifferentiableOn.sum (A:=fun k z => Complex.log (q k z)) ?_
    intro k hk
    have h := mem_range.mp hk
    exact ((ha _ h).div (ha _ h.le) (hv _ h.le)).clog (hq k h)
  have he (z) (hz : z ∈ tubo r) : Complex.exp (g z) = f z := by
    have h (m : ℕ) (hm : m ≤ N) :
        Complex.exp (∑ k ∈ range m, Complex.log (q k z)) = a m z := by
      induction m with
      | zero => simp [a,ht₀,h0]
      | succ m ih =>
        have hu : q m z ≠ 0 := div_ne_zero (hv _ hm z hz) (hv _ (by omega) z hz)
        rw [sum_range_succ,Complex.exp_add,ih (by omega),Complex.exp_log hu]
        exact mul_div_cancel₀ _ (hv _ (by omega) z hz)
    simpa only [g,a,ht₁,Complex.ofReal_one,one_mul] using h N le_rfl
  refine ⟨g,hg,he,?_,?_⟩
  · have hK : tubo r ∈ 𝓝 (0:ℂ) := by
      refine Filter.mem_of_superset (Metric.closedBall_mem_nhds _ (by positivity : 0 < 4*r)) ?_
      exact fun z hz => ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using hz⟩
    have hg₀ : g 0 = 0 := by simp [g,q,a,h0]
    have hl : ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ < Real.pi :=
      ((hg.continuousOn.continuousAt hK).norm.eventually
        (gt_mem_nhds (by simpa [hg₀] using Real.pi_pos : ‖g 0‖ < Real.pi)))
    filter_upwards [eventually_mem_set.mpr hK,hl] with z hz hl'
    have hu := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hl')
    rw [← he z hz,Complex.log_exp hu.1 hu.2.le]
  intro hreal
  have h1 : (1:ℂ) ∈ tubo r :=
    ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using (Metric.mem_closedBall_self
      (x:=(1:ℂ)) (by positivity : 0 ≤ 4*r))⟩
  have hi : (g 1).im = 0 := by
    unfold g
    rw [Complex.im_sum]
    refine sum_eq_zero fun k hk => ?_
    have h := mem_range.mp hk
    have hq' : q k 1 ∈ Complex.slitPlane := hq k h 1 h1
    have hi' : (q k 1).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      simp only [q,a,mul_one,map_div₀,hreal _ (ht _ h),hreal _ (ht _ h.le)]
    rw [Complex.log_im]
    exact Complex.arg_eq_zero_iff.mpr ⟨((Complex.mem_slitPlane_iff.mp hq').resolve_right
      (not_not.mpr hi')).le,hi'⟩
  apply Complex.ext
  · rw [Complex.ofReal_re,← he 1 h1,Complex.norm_exp,Real.log_exp]
  · rw [hi,Complex.ofReal_im]

end
end ReinasFibras.Tubo
