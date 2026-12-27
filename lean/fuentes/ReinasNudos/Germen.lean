import ReinasCatalogo

/-! Identificación del primer exceso por homogeneidad y la lectura cúbica. -/
namespace ReinasNudos.Germen
open ReinasCatalogo ReinasCatalogo.Lectura ReinasCatalogo.Piernas Finset Filter ReinasInserta
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2800
variable {ι : Type} [Fintype ι]

theorem escalaWick {d : ℕ} (K : Fin d → Fin d → ℂ) (z : ℂ) (p : ℕ) (u : Finset (Fin d)) :
    wick (fun i j => z*K i j) p u = z^p * wick K p u := by
  induction p generalizing u with
  | zero => simp [wick]
  | succ p ih =>
    by_cases hu : u.Nonempty
    · simp only [wick,dif_pos hu,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ih,pow_succ]
      ring
    · simp [wick,hu]

theorem escala (w : ι → ℂ) (A : ι → ι → ℂ) (z : ℂ) (l v : ℕ) :
    V w (fun i j => z * A i j) l v = z^(v+l) * V w A l v := by
  unfold V
  rw [mul_left_comm (z^(v+l))]
  refine congrArg (fun x : ℂ => algebraMap ℂ ℂ ((v.factorial:ℂ)⁻¹) * x) ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  unfold junta
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [escalaWick (fun i j => A (f (c.index i)) (f (c.index j)))]
  ring

theorem regular (w : ι → ℂ) (A : ℂ → ι → ι → ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) (l v : ℕ) :
    AnalyticAt ℂ (fun z => V w (A z) l v) 0 := by
  unfold V
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_sum
  intro c _
  unfold junta
  apply Finset.analyticAt_sum
  intro f _
  apply AnalyticAt.fun_mul analyticAt_const
  apply regularWick
  exact fun _ _ => ha _ _

theorem vueltas (w : ι → ℂ) (A : ℂ → ι → ι → ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) (he : ∀ i, A 0 i i = 0) :
    DivisibleOrigen 4 (fun z => V w (fun i j => z * A z i j) 1 1) := by
  unfold V
  apply Corte.porConstante
  apply Corte.agrega
  intro c hc
  unfold junta
  apply Corte.agrega
  intro f _
  apply Corte.porConstante
  have hh := (mem_filter.mp hc).2.1
  apply Corte.porPatas (j:=2) (p:=2)
  intro i t
  have ht : c.index t = c.index i := by
    apply Fin.ext
    have h1 := (c.index t).isLt
    have h2 := (c.index i).isLt
    omega
  rw [ht]
  let a := f (c.index i)
  refine ⟨dslope (fun z => A z a a) 0,(pendiente (ha a a)).differentiableAt,?_⟩
  apply Eventually.of_forall
  intro z
  change z * A z a a = z^2 * dslope (fun z => A z a a) 0 z
  rw [sq,mul_assoc,diferencia,he,sub_zero]

theorem extrae {f g p : ℂ → ℂ} (j : ℕ)
    (hg : AnalyticAt ℂ g 0) (hp : DifferentiableAt ℂ p 0)
    (he : ∀ᶠ z : ℂ in 𝓝 0, f z = g z + z^j * p z) :
    lee j f = lee j g + p 0 := by
  induction j generalizing f g with
  | zero => simpa [lee] using he.self_of_nhds
  | succ j ih =>
    apply ih (pendiente hg)
    have h₀ : f 0 = g 0 := by simpa using he.self_of_nhds
    filter_upwards [he] with z hz
    by_cases hz₀ : z = 0
    · subst z
      rw [dslope_same,dslope_same]
      have hd := hg.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id' (0:ℂ)).mul ((((hasDerivAt_id' (0:ℂ)).differentiableAt.pow j).mul hp).hasDerivAt))
      have he' : f =ᶠ[𝓝 0] fun z => g z + z * (z^j * p z) := by
        filter_upwards [he] with t ht
        rw [ht,pow_succ',mul_assoc]
      rw [he'.deriv_eq]
      simpa using hd.deriv
    apply mul_left_cancel₀ hz₀
    rw [diferencia,mul_add,diferencia, h₀,hz,pow_succ']
    ring

theorem par {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ z, f (-z) = f z) :
    dslope f 0 0 = 0 := by
  rw [dslope_same]
  have h₁ := hf.differentiableAt.hasDerivAt
  have h₂ : HasDerivAt (fun z => f (-z)) (deriv f 0 * (-1)) 0 := by
    simpa only [Function.comp_def,neg_zero] using
      (show HasDerivAt f (deriv f 0) (-(0:ℂ)) by simpa using h₁).comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
  have he : (fun z => f (-z)) = f := funext h
  rw [he] at h₂
  linear_combination (1/2:ℂ) * (h₁.unique h₂)

theorem tercero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ z, f (-z) = f z) :
    lee 3 f = 0 := by
  apply par (pendiente (pendiente hf))
  intro z
  by_cases hz : z = 0
  · simp [hz]
  have h' : dslope f 0 (-z) = -dslope f 0 z := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    rw [diferencia,neg_mul_neg,diferencia,h]
  apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
  rw [diferencia,neg_mul,diferencia,h',par hf h]
  ring

theorem lectura (w : ι → ℂ) (A : ℂ → ι → ι → ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) (he : ∀ i, A 0 i i = 0)
    {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0) (hd₀ : D 0 = 1) (hp : ∀ z, D (-z) = D z) :
    lee 3 (fun z => S w (fun i j => z * A z i j) (D z) 1) = V w (A 0) 1 2 := by
  obtain ⟨g,hg,hv⟩ := vueltas w A ha he
  let P : ℂ → ℂ := fun z => D z * (z*g z + V w (A z) 1 2)
  have hdP : DifferentiableAt ℂ P 0 :=
    hd.differentiableAt.mul (((hasDerivAt_id' (0:ℂ)).differentiableAt.mul hg).add
      (regular w A ha 1 2).differentiableAt)
  have h₀ : lee 3 D + P 0 = V w (A 0) 1 2 := by simp [P,hd₀,tercero hd hp]
  refine Eq.trans (extrae 3 hd hdP ?_) h₀
  filter_upwards [hv] with z hz
  simp only [S,sum_range_succ,sum_range_zero,Nat.zero_add,Nat.mul_one,zero_add,Nat.reduceAdd,P]
  rw [hz,escala w (A z) z 1 2]
  ring

end
end ReinasNudos.Germen
