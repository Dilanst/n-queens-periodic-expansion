import ReinasEnergia.StirlingWallis

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


/-- El cociente de Wallis fija únicamente la constante de raíz. El resto
a cada orden se obtiene de la misma recurrencia de primitivas. -/
theorem restoWallis {n : ℕ} (hn : 0 < n) :
    |Real.log (2*(n:ℝ) * (valorWallis (2*n))^2) - Real.log angulo| ≤ 1/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := positivoWallis (2*n)
  have hd : 0 < 2*(n:ℝ)*valorWallis (2*n)^2 := by positivity
  have he := encierraWallis n hn
  rw [abs_of_nonpos (sub_nonpos.mpr ((Real.log_le_log_iff hd anguloPos).2 he.1)),
    neg_sub, ← Real.log_div anguloPos.ne' hd.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos anguloPos hd)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hd]
  apply he.2.trans
  rw [← mul_assoc (1/(n:ℝ) + 1) (2*(n:ℝ)) _]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show (1/(n:ℝ)+1)*(2*(n:ℝ)) = 2+2*(n:ℝ) by field_simp; ring]
  linarith

theorem determinaConstante {a : ℝ} (ha : Tendsto restoInicial atTop (𝓝 a)) :
    a = Real.log (2*Real.pi)/2 := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono ?_
    intro n hn
    omega
  have hlim : Tendsto (fun n : ℕ => |2*restoInicial (2*n) - 4*restoInicial n +
      2*Real.log 2 + 2*Real.log angulo - Real.log angulo|) atTop
      (𝓝 |2*a - 4*a + 2*Real.log 2 + 2*Real.log angulo - Real.log angulo|) :=
    (((((ha.comp ht).const_mul 2).sub (ha.const_mul 4)).add
      tendsto_const_nhds).add tendsto_const_nhds |>.sub tendsto_const_nhds).abs
  have h0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hle := le_of_tendsto_of_tendsto hlim h0 (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← logWallis n hn]
    exact restoWallis hn)
  have heq := abs_nonpos_iff.mp hle
  unfold angulo at heq
  rw [Real.log_div Real.pi_pos.ne' (by norm_num)] at heq
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  linarith only [heq]

theorem wallis : LeyWallis := by
  obtain ⟨a,ha⟩ := constanteStirling
  rw [determinaConstante ha] at ha
  exact ha

theorem stirlingPi : LeyStirlingPi := fun j _ => restoStirling wallis j

end
end ReinasEnergia
