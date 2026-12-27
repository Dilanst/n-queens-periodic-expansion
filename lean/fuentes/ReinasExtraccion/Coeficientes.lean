import ReinasRecorte
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Incluye el grado cero. Los grados positivos coinciden por definición
    con el coeficiente utilizado por el recorte. -/
def jet (f : ℂ → ℂ) (k : ℕ) := colaGermen f k 0

variable {f g : ℂ → ℂ}

theorem jetCero (f : ℂ → ℂ) : jet f 0 = f 0 := rfl

theorem jetSig (f : ℂ → ℂ) (k : ℕ) : jet f (k+1) = jet (dslope f 0) k := by
  suffices colaGermen f (k+1) = colaGermen (dslope f 0) k by
    unfold jet
    rw [this]
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun u => dslope u 0) ih

theorem analiticaPendiente (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨S,hS,h⟩ := hf.eventually_analyticAt.exists_mem
  have H : DifferentiableOn ℂ f S := fun z hz =>
    (h z hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hS).mpr H).analyticAt hS

theorem zPendiente (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa using sub_smul_dslope f 0 z

theorem jetCongr (h : f =ᶠ[𝓝 0] g) (k : ℕ) : jet f k = jet g k := by
  induction k generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ k ih =>
    rw [jetSig,jetSig]
    apply ih
    filter_upwards [h] with z hz
    by_cases h₀ : z = 0
    · subst z
      rw [dslope_same,dslope_same,h.deriv_eq]
    · apply mul_left_cancel₀ h₀
      rw [zPendiente,zPendiente,hz,h.eq_of_nhds]

theorem jetSuma (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    jet (fun z => f z + g z) k = jet f k + jet g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have h : dslope (fun z => f z + g z) 0 = fun z => dslope f 0 z + dslope g 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        simp only [dslope_same]
        exact deriv_add hf.differentiableAt hg.differentiableAt
      · apply mul_left_cancel₀ hz
        rw [mul_add,zPendiente,zPendiente,zPendiente]
        ring
    rw [jetSig,jetSig f,jetSig g,h,ih (analiticaPendiente hf) (analiticaPendiente hg)]

theorem jetEscala (c : ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jet (fun z => c * f z) k = c * jet f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h : dslope (fun z => c * f z) 0 = fun z => c * dslope f 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        simp only [dslope_same]
        exact (hf.differentiableAt.hasDerivAt.const_mul c).deriv
      · apply mul_left_cancel₀ hz
        rw [mul_left_comm z c,zPendiente,zPendiente]
        ring
    rw [jetSig,jetSig f,h,ih (analiticaPendiente hf)]

theorem jetProducto (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    jet (fun z => f z * g z) k = ∑ i ∈ range (k+1), jet f i * jet g (k-i) := by
  induction k generalizing f with
  | zero => simp [jetCero]
  | succ k ih =>
    have h : dslope (fun z => f z * g z) 0 =
        fun z => dslope f 0 z * g z + f 0 * dslope g 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        simp only [dslope_same]
        exact deriv_mul hf.differentiableAt hg.differentiableAt
      · apply mul_left_cancel₀ hz
        rw [mul_add,← mul_assoc,mul_left_comm z (f 0),zPendiente,zPendiente,zPendiente]
        ring
    have hd := analiticaPendiente hf
    have he := analiticaPendiente hg
    rw [jetSig,h,jetSuma (f := fun z => dslope f 0 z * g z) (g := fun z => f 0 * dslope g 0 z)
        (hd.mul hg) (analyticAt_const.mul he),jetEscala _ he,ih hd,
      sum_range_succ' _ (k+1)]
    simp only [jetSig, jetCero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

theorem jetZ (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jet (fun z => z * f z) (k+1) = jet f k := by
  rw [jetSig]
  have hh : dslope (fun z => z * f z) 0 = f := by
    funext z
    by_cases hz : z = 0
    · subst z
      rw [dslope_same]
      simpa using ((hasDerivAt_id' (0:ℂ)).mul hf.differentiableAt.hasDerivAt).deriv
    · apply mul_left_cancel₀ hz
      rw [zPendiente,zero_mul,sub_zero]
  rw [hh]

theorem jetDeriv (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jet (deriv f) k = ((k:ℂ)+1) * jet f (k+1) := by
  induction k generalizing f with
  | zero => simp [jetSig,jetCero,dslope_same]
  | succ k ih =>
    have hd := analiticaPendiente hf
    have he : deriv f =ᶠ[𝓝 0] (fun z => dslope f 0 z + z * deriv (dslope f 0) z) := by
      have idf : f = fun z => z * dslope f 0 z + f 0 := by
        funext z; rw [zPendiente]; ring
      filter_upwards [hd.eventually_analyticAt] with z hz
      have h := (((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).add_const (f 0)).deriv
      calc
        deriv f z = deriv (fun y => y * dslope f 0 y + f 0) z := congrArg (fun u => deriv u z) idf
        _ = _ := by simpa using h
    rw [jetCongr he, jetSuma (g := fun z => z * deriv (dslope f 0) z) hd (analyticAt_id.mul hd.deriv),jetZ hd.deriv,
      ih hd,jetSig f (k+1)]
    push_cast
    ring

end
end ReinasExtraccion
