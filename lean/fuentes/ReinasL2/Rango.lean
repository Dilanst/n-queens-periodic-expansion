import ReinasL2.EnunciadosRango

namespace ReinasL2
open ReinasOperador Set
open scoped RealInnerProductSpace

theorem radial : LeyRadial := by
  intro E _ _ K δ h v
  by_cases hv : v = 0
  · apply h; simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := (‖v‖)⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have he : K v = ‖v‖ • K w := by
    rw [← map_smul]
    exact congrArg K (smul_inv_smul₀ hp.ne' v).symm
  have hw' := h w hw
  unfold Posicion at hw' ⊢
  rw [innerₗ_apply] at hw'
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hp, map_smul K ‖v‖ (K w),← smul_add,innerₗ_apply,
    real_inner_smul_left,real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg ‖v‖)]

theorem rango : LeyRango := by
  intro E _ _ _ K δ hd had
  refine ⟨fun h v _ => h (K v),?_⟩
  intro h u
  let S := LinearMap.range K.toLinearMap
  let V := S.topologicalClosure
  let v : E := V.orthogonalProjection u
  have closed : IsClosed {x | Posicion K δ x} := by
    exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((continuous_id.add K.continuous).inner continuous_id)
  have cover : (S : Set E) ⊆ {x | Posicion K δ x} := by
    rintro _ ⟨w,rfl⟩
    exact radial K δ h w
  have hv : Posicion K δ v := closure_minimal cover closed (V.orthogonalProjection u).property
  have hn : ‖v‖ ≤ ‖u‖ :=
    (V.orthogonalProjection.le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg u) V.orthogonalProjection_norm_le)
  have orth (x : E) : innerₗ E (K x) u = innerₗ E (K x) v := by
    have hKx : K x ∈ V := S.le_topologicalClosure (show K x ∈ S from ⟨x,rfl⟩)
    have he : innerₗ E (K x) (u-v) = 0 :=
      V.sub_orthogonalProjection_mem_orthogonal u (K x) hKx
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  have eq : innerₗ E (K u) u = innerₗ E (K v) v := by
    rw [orth u, had, innerₗ_apply, real_inner_comm,← innerₗ_apply,orth v]
  unfold Posicion at hv ⊢
  rw [map_add,LinearMap.add_apply,eq,show innerₗ E u u = ‖u‖^2 from real_inner_self_eq_norm_sq _]
  rw [map_add,LinearMap.add_apply,show innerₗ E v v = ‖v‖^2 from real_inner_self_eq_norm_sq _] at hv
  have hn' : ‖v‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hn')]

end ReinasL2
