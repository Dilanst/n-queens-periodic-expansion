import ReinasMomentos.ResiduoMeta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

open ReinasOperador ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas

theorem errorDisco : LeyErrorDisco := by
  intro n x t ε v w hn hx ht he hv hf hw hd
  let y := levanta x
  have fijo := (campoFijoC hn hx t _).mp hf
  have lip := ((bolaCerrada bajoPos altoPos).2.2 hn (bandaLevanta hx) ht).2 v w hv hw
  have h (i) : ‖v i - w i‖ ≤ 2*ε := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun a => ‖v a-w a‖)
      ⟨i,mem_univ _⟩
    have hl := lip ‖v j-w j‖ (norm_nonneg _) (fun a => hj a (mem_univ _)) j
    rw [fijo] at hl
    have hh := norm_sub_le (v j - pasoC y t w j) (w j - pasoC y t w j)
    rw [sub_sub_sub_cancel_right] at hh
    exact (hj i (mem_univ _)).trans (by dsimp only [y] at hh;linarith only [hh,hl,hd j])
  intro i
  obtain ⟨ha,hb⟩ := parProyC hn bajoPos altoPos (bandaLevanta hx) (by positivity) h i
  refine ⟨h i,?_,?_⟩
  · simpa only [potencialC, sub_sub_sub_cancel_left, neg_sub_neg] using ha
  · unfold masaC
    rw [← mul_sub,add_sub_add_left_eq_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (bandaLevanta hx i).2 hb (norm_nonneg _) altoPos.le

theorem derivadaCirculo {R M : ℝ} {f : ℂ → ℂ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hb : ∀ t : ℂ, ‖t‖ = R → ‖f t‖ ≤ M) : |(deriv f 0).re| ≤ M / R := by
  let r : NNReal := ⟨R,hr.le⟩
  have hh := hf.hasFPowerSeriesOnBall (R:=r) (show (0:NNReal) < r from hr)
  rw [hh.hasFPowerSeriesAt.deriv]
  have h := cotaCirculo hr hb 1
  rw [pow_one,←div_eq_mul_inv] at h
  exact h

end
end ReinasMomentos
