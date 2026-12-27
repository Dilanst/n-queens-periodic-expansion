import ReinasL2.EnunciadosAccion
import ReinasL2.Clases
import ReinasL2.Medible
import ReinasL2.Fubini

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 650000

theorem filaL2 : LeyFila := filaCon medibleH
theorem integrableL2 : LeyIntegrable := integrableCon filaL2
theorem parL2 : LeyPar := parCon filaL2
theorem cotaColumna : LeyCotaCol := cotaColCon filaL2

theorem integralPuntual : LeyIntegralPuntual := by
  intro P hp v x
  exact (parL2 hp x _ _ (canonica v)).2

theorem cotaPuntual : LeyCotaPuntual := by
  intro P hp M hc v x
  have hi : |imagen P v x| ≤ ‖columnas P x‖ * ‖v‖ := by
    rw [imagen,innerₗ_apply]
    exact abs_real_inner_le_norm (columnas P x) v
  rw [← sq_abs (imagen P v x)]
  apply (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (cotaColumna hp hc x) (sq_nonneg _)

theorem accionL2 : LeyAccion := by
  letI : IsFiniteMeasure tab := finita
  intro P hp v
  obtain ⟨M,hc⟩ := controlH hp
  have h : AEStronglyMeasurable (imagen P v) tab := by
    rw [funext (integralPuntual hp v)]
    exact medibleIntegral tab (medibleH hp) (simetria P) hc.1 hc.2.1 (integrableClase v)
  have bound : ∀ᵐ x ∂tab, ‖imagen P v x‖ ≤ Real.sqrt (6*M^2*‖v‖^2) := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (cotaPuntual hp hc v x)
  have hm : MemLp (imagen P v) 2 tab := MemLp.of_bound h _ bound
  exact representaClase hm

theorem sumaAccion : LeySumaAccion := by
  intro P hp u v
  apply Lp.ext
  apply (accionL2 hp (u+v)).2.symm.trans
  apply EventuallyEq.trans _ (Lp.coeFn_add (accion P u) (accion P v)).symm
  have hh : imagen P (u+v) = imagen P u + imagen P v := by
    funext x
    exact map_add (innerₗ Espacio (columnas P x)) u v
  rw [hh]
  exact (accionL2 hp u).2.add (accionL2 hp v).2

theorem escalarAccion : LeyEscalarAccion := by
  intro P hp t v
  apply Lp.ext
  apply (accionL2 hp (t • v)).2.symm.trans
  apply EventuallyEq.trans _ (Lp.coeFn_smul t (accion P v)).symm
  have hh : imagen P (t • v) = t • imagen P v := by
    funext x
    exact map_smul (innerₗ Espacio (columnas P x)) t v
  rw [hh]
  filter_upwards [(accionL2 hp v).2] with x he
  simp only [Pi.smul_apply,he]

theorem cotaAccion : LeyCotaAccion := by
  intro P hp M hc v
  have hm := hc.1
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 6*M*‖v‖ by positivity)).mp
  exact (cuadrado (accionL2 hp v) (cotaPuntual hp hc v)).trans (by apply le_of_eq; ring)

theorem lineal : LeyLineal := by
  intro P hp
  let A : Espacio →ₗ[ℝ] Espacio :=
    { toFun := accion P
      map_add' := sumaAccion hp
      map_smul' := escalarAccion hp }
  obtain ⟨M,hM⟩ := controlH hp
  let K := A.mkContinuous (6*M) (cotaAccion hp hM)
  refine ⟨K,fun _ => rfl,?_⟩
  intro B hb
  have hb0 := hb.1
  exact K.opNorm_le_bound (by positivity) (cotaAccion hp hb)

theorem adjunto : LeyAdjunto := by
  letI : IsFiniteMeasure tab := finita
  intro P hp u v
  obtain ⟨M,hc⟩ := controlH hp
  rw [(integralClase (accionL2 hp u) (canonica v)).2,
      (integralClase (canonica u) (accionL2 hp v)).2,
      funext (integralPuntual hp u),funext (integralPuntual hp v)]
  exact simetriaIntegral tab (medibleH hp) (simetria P) hc.1 hc.2.1
    (integrableClase u) (integrableClase v)

end
end ReinasL2
