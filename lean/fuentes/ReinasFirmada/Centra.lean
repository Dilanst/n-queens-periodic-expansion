import ReinasFirmada.Cuadros
import Mathlib.Analysis.Calculus.Rademacher

namespace ReinasFirmada.Plano
open Finset Filter Topology MeasureTheory ReinasEnergia ReinasRefina.Centros
open ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasMetas.Malla
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {n : ℕ} {f : ℝ × ℝ → ℝ} {K : ℝ≥0}

def hijo (p : PuntoV n) (r : PuntoV 2) := coordenada (bloque n 2 (p,r))

theorem cercaHijo (p : PuntoV n) (r : PuntoV 2) :
    ‖hijo p r - coordenada p‖ ≤ 1/(n:ℝ) := by
  rw [Prod.norm_def]
  exact max_le (by rw [Real.norm_eq_abs]; exact ReinasRefina.Centros.centro p.1 r.1)
    (by rw [Real.norm_eq_abs]; exact ReinasRefina.Centros.centro p.2 r.2)

theorem dosCentros (i : Fin n) :
    medio (divide n 2 (i,0)) + medio (divide n 2 (i,1)) = 2*medio i := by
  have a (j : Fin 2) : (divide n 2 (i,j)).val = j.val + 2*i.val := rfl
  have hp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  simp only [medio,a,Fin.val_zero,Fin.val_one,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem simetriaLocal (p : PuntoV n) :
    ∑ r : PuntoV 2, (hijo p r - coordenada p) = 0 := by
  have ha := dosCentros p.1
  have hb := dosCentros p.2
  apply Prod.ext
  · simp only [PuntoV,Fintype.sum_prod_type,Fin.sum_univ_two]
    change (medio (divide n 2 (p.1,0))-medio p.1+(medio (divide n 2 (p.1,0))-medio p.1))+
      (medio (divide n 2 (p.1,1))-medio p.1+(medio (divide n 2 (p.1,1))-medio p.1)) = 0
    linarith
  · simp only [PuntoV,Fintype.sum_prod_type,Fin.sum_univ_two]
    change (medio (divide n 2 (p.2,0))-medio p.2+(medio (divide n 2 (p.2,1))-medio p.2))+
      (medio (divide n 2 (p.2,0))-medio p.2+(medio (divide n 2 (p.2,1))-medio p.2)) = 0
    linarith

def muestra (f : ℝ × ℝ → ℝ) (n : ℕ) :=
  promedioPlano (fun p : PuntoV n => f (coordenada p))

def cambio (f : ℝ × ℝ → ℝ) (p : PuntoV n) :=
  (n:ℝ) * (∑ r : PuntoV 2, (f (hijo p r) - f (coordenada p))) / 4

theorem expresa (f : ℝ × ℝ → ℝ) (n : ℕ) :
    promedioPlano (cambio f (n:=n)) = (n:ℝ)*(muestra f (2*n) - muestra f n) := by
  have t := Equiv.sum_comp (bloque n 2) (fun p => f (coordenada p))
  rw [Fintype.sum_prod_type] at t
  unfold muestra promedioPlano cambio
  rw [← t]
  simp only [hijo,sum_sub_distrib,sum_const,card_univ,PuntoV,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat, ← mul_sum, ← sum_div]
  ring

theorem promedia {v : PuntoV 2 → ℝ} {D : ℝ}
    (h : ∀ r, |v r| ≤ D) : |∑ r, v r| ≤ 4*D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp [PuntoV]

theorem dominaCambio (hf : LipschitzOnWith K f cuadrado) (p : PuntoV n) :
    |cambio f p| ≤ K := by
  have hp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt p.1.isLt)
  have t (r : PuntoV 2) : |f (hijo p r) - f (coordenada p)| ≤ (K:ℝ)*(1/n) := by
    rw [← Real.dist_eq]
    apply (hf.dist_le_mul (hijo p r) (pertenece _) _ (pertenece p)).trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (cercaHijo p r) (by positivity)
  rw [cambio,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (promedia t) hp.le)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  field_simp

theorem limiteCambio (x : ℝ × ℝ) (hd : DifferentiableWithinAt ℝ f cuadrado x) :
    Tendsto (fun n : ℕ => escalon (cambio f (n:=n)) x) atTop (𝓝 (0:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := fderivWithin ℝ f cuadrado x
  have hdv : HasFDerivWithinAt f d cuadrado x := hd.hasFDerivWithinAt
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasFDerivAtFilter_iff_isLittleO.mp hdv).bound (show 0<ε/8 by positivity))
  have hs : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n hn hp
  have hp' : (0:ℝ)<n := by exact_mod_cast hp
  rcases unica (cambio f (n:=n)) x with he|⟨p,he,hp₀⟩
  · rw [he,dist_self]; exact hε
  let r := fun y => f y - f x - d (y-x)
  have hr (y : ℝ × ℝ) (hy : y ∈ cuadrado) (hz : ‖y-x‖ ≤ 2/(n:ℝ)) :
      |r y| ≤ (ε/8)*(2/n) := by
    have hm : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact hz.trans_lt hn
    have h₀ : ‖r y‖ ≤ (ε/8)*‖y-x‖ := hsmall ⟨hm,hy⟩
    rw [← Real.norm_eq_abs]
    exact h₀.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have h (i : PuntoV 2) :
      |r (hijo p i) - r (coordenada p)| ≤ (ε/8)*(2/n)+(ε/8)*(2/n) := by
    apply (abs_sub _ _).trans
    refine add_le_add (hr _ (pertenece (bloque n 2 (p,i))) ?_) (hr _ (pertenece p) ?_)
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (coordenada p) _).trans
        ((add_le_add (cercaHijo p i) hp₀).trans_eq (by ring))
    · exact hp₀.trans (div_le_div_of_nonneg_right (by norm_num) hp'.le)
  have eq : ∑ i : PuntoV 2, (f (hijo p i) - f (coordenada p)) =
      ∑ i : PuntoV 2, (r (hijo p i) - r (coordenada p)) := by
    have hstep (i : PuntoV 2) : r (hijo p i) - r (coordenada p) =
        (f (hijo p i)-f (coordenada p))-d (hijo p i-coordenada p) := by
      simp only [r,map_sub]
      ring
    simp only [hstep]
    conv => rhs; rw [sum_sub_distrib,← map_sum,simetriaLocal,map_zero,sub_zero]
  rw [he,Real.dist_eq,sub_zero,cambio,eq,abs_div,abs_mul,abs_of_pos hp',
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (promedia h) hp'.le)
    (by norm_num : (0:ℝ) ≤ 4)).trans_lt ?_
  calc
    _ = ε/2 := by field_simp; ring
    _ < ε := by linarith

theorem sinPrimerGrado (hf : LipschitzOnWith K f cuadrado) :
    Tendsto (fun n : ℕ => (n:ℝ)*(muestra f (2*n) - muestra f n)) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict cuadrado) :=
    ⟨by rw [Measure.restrict_apply_univ,cuadrado]; exact isCompact_Icc.measure_lt_top⟩
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd : ∀ᵐ x ∂volume.restrict cuadrado,
      Tendsto (fun n : ℕ => escalon (cambio f (n:=n)) x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hf.ae_differentiableWithinAt (μ:=volume) measurableSet_Icc] with x hx
    exact limiteCambio x hx
  have hdom (n : ℕ) (x : ℝ × ℝ) : ‖escalon (cambio f (n:=n)) x‖ ≤ (K:ℝ) := by
    rcases unica (cambio f (n:=n)) x with e|⟨p,e,_⟩
    · rw [e,norm_zero]; exact K.2
    · rw [e,Real.norm_eq_abs]; exact dominaCambio hf p
  have ht := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict cuadrado) (F:=fun n => escalon (cambio f (n:=n)))
    (f:=fun _ => (0:ℝ)) (fun _ => (K:ℝ))
    (fun n => (integra (cambio f (n:=n))).1.aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall (hdom n)) hd
  simp only [fun (n : ℕ) => (integra (cambio f (n:=n))).2,expresa,integral_zero] at ht
  exact ht

end
end ReinasFirmada.Plano
