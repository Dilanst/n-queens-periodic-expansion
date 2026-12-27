import ReinasMomentos.DiscoCampos
import ReinasMomentos.DiscoMargenMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem margenC : LeyMargenC := by
  intro n x t hn hx ht v hv i p
  have hu := altoPos
  have hl := bajoPos
  have hR := (bolaCerrada bajoPos altoPos).1
  have hA : 1 ≤ amplificaC bajo alto := by
    unfold amplificaC
    exact le_add_of_nonneg_right (by unfold tasa; positivity)
  have h₁ : radioC bajo alto ≤ 1/2 :=
    (le_mul_of_one_le_left hR.le hA).trans radioMedio
  have h₂ : ‖p‖ ≤ 2*alto := (bandaCampos hn hx v hv i).2.2
  have he : ‖t*p‖ ≤ 1/100 := by
    rw [norm_mul]
    refine (mul_le_mul ht h₂ (norm_nonneg _) ((norm_nonneg t).trans ht)).trans ?_
    unfold radioT
    rw [show radioC bajo alto / (100 * alto) * (2 * alto) = radioC bajo alto / 50 by
      field_simp; ring]
    linarith only [h₁]
  have h (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1/2 ≤ ‖1-z‖ := by
    have h' := norm_add_le (1-z) z
    rw [sub_add_cancel,norm_one] at h'
    linarith only [h',hz]
  refine ⟨h _ (by linarith only [he]),h _ ?_⟩
  rw [mul_assoc,norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  linarith only [he]

end
end ReinasMomentos
