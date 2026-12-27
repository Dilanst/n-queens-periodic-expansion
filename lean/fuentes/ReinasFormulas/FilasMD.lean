import ReinasFormulas.FilasMC

/-! # Los coeficientes del campo de las trazas, con eslabones muestreados

Como `ReinasTercero/Filas3E`: el campo es la mitad de log det B, su derivada es −tr(V K)/2 y los chorros de V K
son sumas de palabras. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto ReinasExistencia
open ReinasC2Cierre.Celdas (clave)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {r n : ℕ}

theorem fp_ChP (hM : LeyMargenMuestra) (h : fi_Ch fp_tablas r fi_T) : fi_Ch fp_lineas r fi_p :=
  (((fp_ChD h hM).escala (-1)).inversa (Eventually.of_forall fun n l => by
    rw [fi_inicioD,mul_zero])).escala (-1)

theorem fp_MoK (hM : LeyMargenMuestra) (h : ∀ r, fi_Ch fp_tablas r fi_T) (r : ℕ) :
    fp_Mo r fun n => fi_der (fi_A n) :=
  fp_Mo.deriv (A := fi_A) ((fp_MoTabla (fp_ChP hM (h (r+1))) (fp_ChG (h (r+1)))).mas
    (fp_MoEje (fp_ChP hM (h (r+1)))))

/-- Multiplicar por V conserva los chorros. -/
theorem fp_MoV (hM : LeyMargenMuestra) (h : ∀ r, fi_Ch fp_tablas r fi_T) (r : ℕ)
    {C : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ} (hC : fp_Mo r C) : fp_Mo r fun n t => fi_V n t * C n t := by
  induction r generalizing C with
  | zero => exact fp_Mo.nada ((fi_anV leyMargen).por hC.1)
  | succ r ih =>
    have hC' := hC.baja (Nat.le_succ r)
    refine fp_Mo.sube ((fi_anV leyMargen).por hC.1) (hC.cero.desde ?_) ?_
      (((ih (fp_MoK hM h r)).por (ih hC')).mas (ih hC.deriv))
    · filter_upwards [fi_detB] with n hd
      rw [fi_V,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
    · filter_upwards [fi_derivaV leyMargen,(fi_anV leyMargen).cerca,hC.1.cerca] with n d a b
      filter_upwards [d,a,b] with t d a b
      rw [fi_derPor a b,d.2]
      simp only [Matrix.mul_assoc]

/-- Los coeficientes del campo de las trazas tienen límite con error o(1/n). -/
theorem fp_planaTraza (hM : LeyMargenMuestra) (hL : LeyLazosMuestra) (h : ∀ r, fi_Ch fp_tablas r fi_T) (k : ℕ) :
    ∃ t, Plano (fun n => bfis.coef (k+1) n) t := by
  have hP := fp_MoV hM h (k+1) (fp_MoK hM h (k+1))
  obtain ⟨s,hs⟩ := (hP.2 k (Nat.lt_succ_self k)).traza hL
  refine ⟨_,cambiaPlano ?_ (fc_plano_mul (fc_plano_const (1/((k+1).factorial:ℝ)))
    (fc_plano_mul (fc_plano_const (-(1/2))) hs))⟩
  filter_upwards [fi_campo leyMargen,fi_derivaV leyMargen,fi_anB leyMargen,fi_detB,hP.1] with n c d hB hd hA
  have key : dM (k+1) (campoB n) = -(1/2) * (Matrix.of fun a b => dM k fun t =>
      (fi_V n t * fi_der (fi_A n) t) a b).trace := by
    have e : deriv (campoB n) =ᶠ[𝓝 0] fun t => -(1/2) * ∑ a, (fi_V n t * fi_der (fi_A n) t) a a := by
      have hl : ∀ᶠ t : ℝ in 𝓝 0, deriv (campoB n) t = deriv (fun t => 1/2 * Real.log (fi_B n t).det) t := by
        filter_upwards [eventually_eventually_nhds.mpr c] with t c using Filter.EventuallyEq.deriv_eq c
      filter_upwards [hl,d,(fi_indices hB hd).2.2] with t hl d j
      rw [hl,deriv_const_mul_field,j,d.1,Matrix.trace_neg]
      change _ = -(1/2) * (fi_V n t * fi_der (fi_A n) t).trace
      ring
    have as (a : LinFis n) : AnalyticAt ℝ (fun t => (fi_V n t * fi_der (fi_A n) t) a a) 0 := hA a a
    rw [dMs,dMc k e,dMmul k _ (Finset.analyticAt_sum (f := fun a t => (fi_V n t * fi_der (fi_A n) t) a a) _
      fun a _ => as a),dMsum _ (fun a t => (fi_V n t * fi_der (fi_A n) t) a a) k as]
    rfl
  change _ = dM (k+1) (campoB n) / ((k+1).factorial:ℝ)
  rw [key]
  ring

end
end ReinasTercero
