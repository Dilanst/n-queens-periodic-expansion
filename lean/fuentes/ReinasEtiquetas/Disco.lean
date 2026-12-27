import ReinasFisica
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Control de la media con un disco de tamaño independiente del menor. -/
namespace ReinasEtiquetas.Disco
open Metric
noncomputable section
set_option maxHeartbeats 1600000
variable {f : ℂ → ℂ} {r N R : ℝ}

theorem maximo {x : ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall x r))
    (hN : ∀ z : ℂ, ‖z-x‖ = r → ‖f z‖ ≤ N) :
    ∀ z ∈ closedBall x r, ‖f z‖ ≤ N := by
  have hd : DiffContOnCl ℂ f (ball x r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hr.ne']
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
  · rw [frontier_ball _ hr.ne']
    intro w hw
    exact hN w (by simpa only [mem_sphere,dist_eq_norm] using hw)
  rwa [closure_ball _ hr.ne']

theorem pendiente (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 1 r))
    (hN : ∀ z ∈ closedBall (1:ℂ) r, ‖f z‖ ≤ N) :
    DifferentiableOn ℂ (dslope f 1) (closedBall 1 r) ∧
    ∀ z ∈ closedBall (1:ℂ) r, ‖dslope f 1 z‖ ≤ 2*N/r := by
  have hg := (Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds 1 hr)).mpr hf
  refine ⟨hg, maximo hr hg ?_⟩
  intro z hz
  have h := (norm_sub_le (f z) (f 1)).trans
    (add_le_add (hN z (by rw [mem_closedBall,dist_eq_norm,hz])) (hN 1 (mem_closedBall_self hr.le)))
  rw [← sub_smul_dslope f 1 z, norm_smul,hz] at h
  rw [le_div_iff₀ hr]
  linarith only [h]

def lineal (N R : ℝ) := 2*N/(R-1)
def cuadratico (N R : ℝ) := 2*lineal N R/(R-1)

theorem segundo (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hN : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ N) :
    ‖deriv f 1‖ ≤ lineal N R ∧
    ∀ y : ℝ, |y-1| ≤ R-1 →
      ‖f y - f 1 - ((y:ℂ)-1)*deriv f 1‖ ≤ cuadratico N R*(y-1)^2 := by
  have hr : 0 < R-1 := by linarith
  have hsub : closedBall (1:ℂ) (R-1) ⊆ closedBall 0 R := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ht := norm_sub_norm_le z (1:ℂ)
    rw [norm_one] at ht
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith
  have hb := maximo (x:=0) (show 0 < R by linarith) hf (fun z hz =>
    hN z (by rwa [sub_zero] at hz))
  obtain ⟨hd,h1⟩ := pendiente hr (hf.mono hsub) (fun z hz => hb z (hsub hz))
  have h2 := (pendiente hr hd h1).2
  refine ⟨by rw [←dslope_same]; exact h1 1 (mem_closedBall_self hr.le),?_⟩
  intro y hy
  have he : ‖(y:ℂ)-1‖ = |y-1| := by rw [←Complex.ofReal_one, ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht := h2 y (by rwa [mem_closedBall,dist_eq_norm,he])
  have hid : f y - f 1 - ((y:ℂ)-1)*deriv f 1 =
      ((y:ℂ)-1)^2 * dslope (dslope f 1) 1 y := by
    have eq (g : ℂ → ℂ) : ((y:ℂ)-1) * dslope g 1 y = g y - g 1 :=
      sub_smul_dslope g 1 y
    rw [pow_two,mul_assoc,eq (dslope f 1),dslope_same,mul_sub,eq f]
  rw [hid,norm_mul,norm_pow,he,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end
end ReinasEtiquetas.Disco

