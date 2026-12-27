import ReinasCorrespondencia.Cauchy
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasOperador ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {U : Atomos} {L : Finset ℕ} {x : Finset ℕ → ℂ → ℂ}
    {s : ℕ} {R B : ℝ}

def accion (U : Atomos) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) := ∑ e ∈ U, x e z

/-- El radio y el presupuesto valen para la máscara de trabajo, incluso si
    hay átomos del padre que ahora están inactivos. -/
structure Disco (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (s : ℕ) (R B : ℝ) : Prop where
  radio : 0 < R
  cota : 0 ≤ B
  regular : ∀ e ∈ U, DifferentiableOn ℂ (x e) (Metric.closedBall 0 R)
  activo : ∀ e ∈ U, ¬e ⊆ L → ∀ z : ℂ, ‖z‖ = R → x e z = x e 0
  borde : ∀ z : ℂ, ‖z‖ = R → ∑ j ∈ L, (∑ e ∈ U with j ∈ e, ‖x e z - x e 0‖) ≤ (s:ℝ)*B

theorem Disco.analitica (h : Disco U L x s R B) (e) (he : e ∈ U) :
    AnalyticAt ℂ (x e) 0 :=
  (h.regular e he).analyticAt (Metric.closedBall_mem_nhds _ h.radio)

theorem Disco.total (h : Disco U L x s R B) (hv : ∀ e ∈ U, e.Nonempty)
    (z : ℂ) (hz : ‖z‖ = R) : ∑ e ∈ U, ‖x e z - x e 0‖ ≤ (s:ℝ)*B := by
  have hh := h.borde z hz
  simp_rw [sum_filter] at hh
  rw [sum_comm] at hh
  refine le_trans (sum_le_sum ?_) hh
  · intro e he
    by_cases ht : e ⊆ L
    · obtain ⟨j,hj⟩ := hv e he
      have hj' := single_le_sum (f:=fun i => if i ∈ e then ‖x e z - x e 0‖ else (0:ℝ))
        (fun i _ => by dsimp only; split <;> positivity) (ht hj)
      simpa only [if_pos hj] using hj'
    · rw [h.activo e he ht z hz, sub_self, norm_zero]
      exact sum_nonneg fun _ _ => by split <;> positivity


def baseDisco (R B : ℝ) := (1+2*B)/R

theorem Disco.positiva (h : Disco U L x s R B) : 0 ≤ baseDisco R B := by
  have hr := h.radio
  have hb := h.cota
  unfold baseDisco
  positivity

theorem Disco.carga (h : Disco U L x s R B) (hv : ∀ e ∈ U, e.Nonempty)
    (i : ℕ) (hi : 0 < i) : cargaLocal (accion U x) U x i ≤ s*(baseDisco R B)^i := by
  have hr := h.radio
  have hb := h.cota
  have ht : ∑ e ∈ U, ‖jet (x e) i‖ ≤ ((s:ℝ)*B)/R^i := by
    cases i with
    | zero => omega
    | succ k =>
      have he := cauchyConjunto (F:=fun e z => x e z - x e 0) hr
        (fun e he => (h.regular e he).sub (differentiableOn_const _)) (h.total hv) (k+1)
      exact le_trans (le_of_eq (sum_congr rfl fun e he =>
        congrArg norm (jetCentrado (h.analitica e he) k).symm)) he
  unfold cargaLocal accion baseDisco
  rw [jetFinito U x h.analitica]
  refine le_trans (add_le_add ((norm_sum_le _ _).trans ht) ht) ?_
  rw [div_pow,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  have hl : 2*B ≤ (1+2*B)^i := by
    have hk : 1 ≤ 1+2*B := by linarith
    exact le_trans (by linarith : 2*B ≤ 1+2*B) (le_self_pow₀ hk (by omega))
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) s)]

end
end ReinasCorrespondencia
