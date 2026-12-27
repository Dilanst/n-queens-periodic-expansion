import ReinasPaso.AccionMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem cambioAccion : LeyCambioAccion := by
  intro r s a e v p w h4 hw
  have hc := sum_add_sum_compl (a e) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,h4] at hc
  norm_num at hc
  have hl : Real.log (p e) = ∑ j ∈ a e, w j := by rw [hw,Real.log_exp]
  have hp := sum_add_sum_compl (retirados a e) p
  have ht := sum_add_sum_compl (a e) w
  unfold accionHijo accionPadre costeAjuste
  simp only [sum_add_distrib,mul_sub,mul_one,sum_sub_distrib]
  linarith only [hc,hl,hp,ht]

theorem accionDeCampos : LeyAccionDeCampos := by
  intro r s a e v p w ε q he hw hq hp hr
  exact ⟨r,s,a,e,v,p,he,hq,by rw [hw]; exact Real.exp_pos _,hp,hr,
    cambioAccion a e v p w he.2.2.1 hw⟩

end
end ReinasPaso
