import ReinasMomentos.Residuo
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

open ReinasOperador ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas

theorem comparacionCirculo : LeyComparacionCirculo := by
  rintro X g hX ⟨C,N,hC,hp⟩
  have hT := analiticaP.1
  have hr : 0 < margenCauchy := by unfold margenCauchy; positivity
  have ha : 0 < amplificaC bajo alto := by
    have hl := bajoPos
    have hu := altoPos
    unfold amplificaC tasa
    positivity
  refine ⟨errorCampo C / margenCauchy, max 128 N, by unfold errorCampo; positivity,?_⟩
  intro n hn hn' i
  obtain ⟨hg,hb⟩ := hp n (le_of_max_le_right hn) hn'
  have hx := hX n (le_of_max_le_left hn)
  obtain ⟨v,hv,hd,h0⟩ := analiticaP.2 hn' hx
  have hs : Metric.closedBall (0:ℂ) margenCauchy ⊆ discoP :=
    Metric.closedBall_subset_ball (by unfold margenCauchy; linarith only [hT])
  let f := fun t => potencialC (levanta (X n)) (v t) i
  let a := fun t => g n t i
  have hf : HasDerivAt f (respuestaDos X n i : ℂ) 0 :=
    derivadaPotencial X hn' hx v h0 (fun j => (hd j).1) (fun t ht => (hv t ht).2.1) i
  have hg' : DifferentiableAt ℂ a 0 :=
    (hg i).differentiableAt (Metric.closedBall_mem_nhds _ hr)
  have hder := (hf.sub hg'.hasDerivAt).deriv
  have hdif : DifferentiableOn ℂ (fun t => f t - a t) (Metric.closedBall 0 margenCauchy) :=
    ((hd i).2.1.differentiableOn.mono hs).sub (hg i)
  have h (t : ℂ) (ht : ‖t‖ = margenCauchy) :
      ‖f t - a t‖ ≤ errorCampo C / (n:ℝ)^2 := by
    have ht' : ‖t‖ ≤ radioT bajo alto := by unfold margenCauchy at ht; linarith only [ht,hT]
    obtain ⟨w,hw,hw',hg''⟩ := hb t ht
    have eh := (errorDisco hn' hx ht' (by positivity) (hv t ht').1 (hv t ht').2.1 hw hw' i).2.1
    exact (norm_sub_le_norm_sub_add_norm_sub (f t) (potencialC (levanta (X n)) w i)
      (a t)).trans ((add_le_add eh (hg'' i)).trans_eq (by unfold errorCampo;ring))
  have hl := derivadaCirculo hr hdif h
  rw [hder, Complex.sub_re,Complex.ofReal_re] at hl
  exact hl.trans_eq (by ring)

theorem momentoEnCirculo : LeyMomentoEnCirculo := by
  intro F X Y g hf hg hx hp
  obtain ⟨C,N,hC,hc⟩ := comparacionCirculo (fun n hn => (hx n hn).1) hp
  obtain ⟨L,U,B,_,_,hB,hf'⟩ := fuenteFisica hf hg
  have herr : ErrorO 2 (fun n => observaDos Y (respuestaDos X) n - observaDos Y (primeraPrueba g) n) := by
    refine ⟨(2/3)*(5*B)*C,max 128 N,by positivity,?_⟩
    intro n hn hn'
    have hr : 0 < (n:ℝ) := by exact_mod_cast hn'
    have hc' := hc n (le_of_max_le_right hn) hn'
    have hb := (hf' n hn' (Y n) (hx n (le_of_max_le_left hn)).2.2).2
    have hw : (∑ i, masas n i * |fuente (inicial Y n) i|) ≤ 5*B := by
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2.1 ?_).trans_eq ?_
      · rcases i with i|i <;> simp [masas]
      · rw [← sum_mul,masaNewton];field_simp;ring
    have he := precioMixto (s:=fuente (inicial Y n))
      (t:=fun i => respuestaDos X n i - primeraPrueba g n i) hc'
    dsimp only [observaDos]
    rw [← mul_sub,abs_mul]
    have ht := he.trans (mul_le_mul_of_nonneg_right hw (by positivity))
    simp only [parFisico,mul_sub,sum_sub_distrib] at ht
    rw [show |(-2/3:ℝ)| = 2/3 by norm_num]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq (by ring)
  exact ⟨herr, fun ha hb => cuadradoReal hf hg hx ha (pasaCorte herr hb)⟩

end
end ReinasMomentos
