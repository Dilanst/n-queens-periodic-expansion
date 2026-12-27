import ReinasTramo.Entrada
import Mathlib.Analysis.Complex.Schwarz

namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000

/-- La variación se mide contra la entrada en cero. El radio se elige
antes del tamaño de la matriz. Schwarz se aplica a cada entrada con la
misma constante, sin acercar a cero el radio cuando n crece. -/
theorem radioEntrada (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 128 ≤ n →
    ∃ A : ℂ → Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) (Metric.closedBall 0 r)) ∧
      (∀ z ∈ Metric.closedBall (0:ℂ) r, ∀ i j, ‖(A z - A 0) i j‖ ≤ ε/n) ∧
      ∀ t : ℝ, |t| ≤ r → A t = normal n t ∧
        ∀ i, cruce (inc n (raiz n)) univ (respuestaEscala n t) i i ≠ 0 := by
  have hc := cEntradaPos
  have hd := radioDiagPos
  let r := min (radioDiag/2) (ε*radioDiag/(3*cEntrada))
  have hr : 0 < r := by unfold r; positivity
  have hlt : r < radioDiag := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
  refine ⟨r,hr,?_⟩
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨A,ha,hb,ht⟩ := discoEntrada hn
  refine ⟨A,fun i j => (ha i j).mono (Metric.closedBall_subset_closedBall hlt.le),
    ?_,fun t h => ht t (h.trans hlt.le)⟩
  intro z hz i j
  have hzb := Metric.closedBall_subset_ball hlt hz
  let f := fun u : ℂ => A u i j
  have hm : Set.MapsTo f (Metric.ball 0 radioDiag) (Metric.ball (f 0) (3*cEntrada/n)) := by
    intro u hu
    rw [Metric.mem_ball,dist_zero_right] at hu
    have h1 := hb u hu.le i j
    have h0 := hb 0 (by rw [norm_zero]; exact hd.le) i j
    rw [Matrix.sub_apply] at h1 h0
    rw [Metric.mem_ball,dist_eq_norm]
    unfold f
    rw [← sub_sub_sub_cancel_right (A u i j) (A 0 i j)
      ((1 : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℂ) i j)]
    refine (norm_sub_le _ _).trans_lt ((add_le_add h1 h0).trans_lt ?_)
    rw [← add_div]
    exact (div_lt_div_iff_of_pos_right hp).mpr (by linarith only [hc])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((ha i j).mono Metric.ball_subset_closedBall) hm hzb
  rw [Matrix.sub_apply,← dist_eq_norm]
  refine h.trans ?_
  calc
    _ ≤ 3*cEntrada/n/radioDiag * (ε*radioDiag/(3*cEntrada)) :=
      mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hz).trans (min_le_right _ _)) (by positivity)
    _ = _ := by field_simp; ring

end
end ReinasTramo
