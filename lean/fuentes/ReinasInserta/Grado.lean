import ReinasInserta.ActivaCorte
import Mathlib.Analysis.Analytic.Uniqueness

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {m : ℕ}
def bandera (Y : Finset (Fin m)) : Fin m → ℂ := fun i => if i ∈ Y then 1 else 0

theorem banderaSuma (Y : Finset (Fin m)) :
    bandera Y = ∑ j ∈ Y, (fun i => if i = j then (1:ℂ) else 0) := by
  funext i
  simp [sum_apply,bandera]

theorem multilinealFilas {a : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin a => Fin m → ℂ) ℂ) :
    gradoActivo univ (fun Y => (T (fun _ => bandera Y)).re) a := by
  let e : Fin m → Fin m → ℂ := fun j i => if i = j then 1 else 0
  let U : (Fin a → Fin m) → Finset (Fin m) := fun r => univ.image r
  let w := fun r : Fin a → Fin m => (T (fun i => e (r i))).re
  let A := (univ : Finset (Fin m)).powerset.filter (fun W => W.card ≤ a)
  refine ⟨fun W => ∑ r : Fin a → Fin m, if U r = W then w r else 0, ?_⟩
  intro Y _
  have he : T (fun _ => bandera Y) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin a => Y), T (fun i => e (r i)) := by
    simp_rw [banderaSuma]
    exact T.map_sum_finset (fun _ => e) (fun _ => Y)
  dsimp only
  rw [he,Complex.re_sum]
  have hA (r : Fin a → Fin m) : U r ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),card_image_le.trans (by simp)⟩
  calc
    _ = ∑ r : Fin a → Fin m, if U r ⊆ Y then w r else 0 := by
      rw [← sum_filter]
      have sets : Fintype.piFinset (fun _ : Fin a => Y) =
          univ.filter (fun r : Fin a → Fin m => U r ⊆ Y) := by
        ext r
        simp [Fintype.mem_piFinset,U,image_subset_iff]
      rw [sets]
      try rfl
    _ = ∑ r : Fin a → Fin m, ∑ W ∈ A, if W ⊆ Y then
          (if U r = W then w r else 0) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_eq_single_of_mem (U r) (hA r)]
      · simp
      · intro W _ hW; simp [Ne.symm hW]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      by_cases h : W ⊆ Y <;> simp [h]

def rayo (Y : Finset (Fin m)) : ℂ →L[ℂ] (Fin m → ℂ) :=
  (1 : ℂ →L[ℂ] ℂ).smulRight (bandera Y)

theorem normaRayo (Y : Finset (Fin m)) : ‖rayo Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro i
  by_cases hi : i ∈ Y <;> simp [rayo,bandera,hi]

theorem serieRayo {W : (Fin m → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ}
    (h : HasFPowerSeriesAt W p 0) (Y : Finset (Fin m)) :
    HasFPowerSeriesAt (W ∘ rayo Y) (p.compContinuousLinearMap (rayo Y)) 0 := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨r,hr,hrr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius (hrr.trans_le hR.r_le)
  refine ⟨r,?_,hr,?_⟩
  · apply FormalMultilinearSeries.le_radius_of_bound _ C
    intro n
    have hq : ‖p.compContinuousLinearMap (rayo Y) n‖ ≤ ‖p n‖ := by
      refine ((p n).norm_compContinuousLinearMap_le (fun _ => rayo Y)).trans ?_
      simp only [prod_const,card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (normaRayo Y))
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans (hC n)
  · intro z hz
    have hy : rayo Y z ∈ EMetric.ball (0 : Fin m → ℂ) (r : ENNReal) := by
      rw [Metric.emetric_ball_nnreal,Metric.mem_ball,dist_zero_right] at hz ⊢
      exact ((rayo Y).le_of_opNorm_le (normaRayo Y) z).trans_lt (by simpa using hz)
    simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      Function.comp_def,zero_add] using hR.hasSum (EMetric.ball_subset_ball hrr.le hy)

/-- Sólo se exige una misma función de las activaciones cerca de cero.
En el resto del disco basta el potencial univariado de cada cara. -/
def GermenComun (F : Finset (Fin m) → ℂ → ℂ) : Prop :=
  ∃ W : (Fin m → ℂ) → ℂ, AnalyticAt ℂ W 0 ∧
    ∀ Y, ∀ᶠ z in 𝓝 (0:ℂ), F Y z = W (z • bandera Y)

theorem gradoDeGermen {F : Finset (Fin m) → ℂ → ℂ}
    (hd : ∀ Y, DifferentiableOn ℂ (F Y) (Metric.closedBall 0 4)) (h : GermenComun F)
    (a : ℕ) : gradoActivo univ (fun Y => coefActivo (F Y) a) a := by
  obtain ⟨W,⟨p,hp⟩,he⟩ := h
  let d : NNReal := ⟨4,by norm_num⟩
  have hr : 0 < d := by change (0:ℝ) < 4; norm_num
  have hu : (fun Y => coefActivo (F Y) a) = (fun Y => (p a (fun _ => bandera Y)).re) := by
    funext Y
    have h₁ := ((hd Y).hasFPowerSeriesOnBall (R:=d) hr).hasFPowerSeriesAt
    have eq := h₁.eq_formalMultilinearSeries_of_eventually (serieRayo hp Y) (he Y)
    change cauchyPowerSeries (F Y) 0 4 = _ at eq
    unfold coefActivo
    rw [eq,FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [Function.comp_def,rayo]
  rw [hu]
  exact multilinealFilas (p a)

end
end ReinasInserta
