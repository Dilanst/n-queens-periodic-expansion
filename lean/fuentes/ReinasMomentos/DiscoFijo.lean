import ReinasMomentos.DiscoBola
import ReinasMomentos.Disco
import ReinasMomentos.DiscoPicardMetaV2
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

open Filter Topology
theorem velocidadDisco {R : ℝ} (hR : 0 < R)
    {f : (Indice n → ℂ) → (Indice n → ℂ)}
    (hB : ∀ z, bolaC R z → bolaC R (f z))
    (hC : ∀ z w, bolaC R z → bolaC R w →
      ∀ d : ℝ, 0 ≤ d → (∀ i, ‖z i - w i‖ ≤ d) → ∀ i, ‖f z i - f w i‖ ≤ d / 2) :
    (∀ k, bolaC R (f^[k] 0)) ∧
    ∀ w, bolaC R w → f w = w → ∀ k i, ‖w i - f^[k] 0 i‖ ≤ R * (1/2 : ℝ)^k := by
  let X (k : ℕ) := f^[k] 0
  let e (k : ℕ) := R * ((1/2 : ℝ)^k)
  have he (k : ℕ) : 0 ≤ e k := by unfold e; positivity
  have Xs (k) : X (k+1) = f (X k) := Function.iterate_succ_apply' f k 0
  have bs (k) : bolaC R (X k) := by
    induction k with
    | zero => intro i; simp [X,hR.le]
    | succ k ih => rw [Xs]; exact hB _ ih
  refine ⟨bs,?_⟩
  intro w bw fw
  have hw (k) (i) : ‖w i - X k i‖ ≤ e k := by
    induction k generalizing i with
    | zero => simpa only [X,Function.iterate_zero_apply,Pi.zero_apply,sub_zero,e,pow_zero,mul_one] using bw i
    | succ k ih =>
      have h := hC _ _ bw (bs k) _ (he k) ih i
      rw [fw,←Xs] at h
      exact h.trans_eq (by unfold e;rw [pow_succ];ring)
  exact hw

theorem fijaCoordenadas {R : ℝ} (hR : 0 < R)
    {f : (Indice n → ℂ) → (Indice n → ℂ)}
    (hB : ∀ z, bolaC R z → bolaC R (f z))
    (hC : ∀ z w, bolaC R z → bolaC R w →
      ∀ d : ℝ, 0 ≤ d → (∀ i, ‖z i - w i‖ ≤ d) → ∀ i, ‖f z i - f w i‖ ≤ d / 2) :
    ∃! z, bolaC R z ∧ f z = z := by
  let X (k : ℕ) := f^[k] 0
  let e (k : ℕ) := R * ((1/2 : ℝ)^k)
  have he (k : ℕ) : 0 ≤ e k := by unfold e; positivity
  have e₀ : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [mul_zero] using h.const_mul R
  have Xs (k) : X (k+1) = f (X k) := Function.iterate_succ_apply' f k 0
  have bs (k) : bolaC R (X k) := (velocidadDisco hR hB hC).1 k
  have hdist (k m : ℕ) (hm : k ≤ m) (i) : ‖X m i - X k i‖ ≤ e k := by
    induction k generalizing m i with
    | zero => simpa only [X,Function.iterate_zero_apply,Pi.zero_apply,sub_zero,e,pow_zero,mul_one] using bs m i
    | succ k ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [Xs m,Xs k]
        exact (hC _ _ (bs m) (bs k) _ (he k) (ih m (by omega)) i).trans_eq
          (by unfold e;rw [pow_succ];ring)
  have lim (i : Indice n) : ∃ z, Tendsto (fun k => X k i) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨k,hk⟩ := (e₀.eventually (gt_mem_nhds hε)).exists
    refine ⟨k,fun m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hdist k m hm i).trans_lt hk
  choose z hz using lim
  have bz : bolaC R z := fun i => le_of_tendsto (hz i).norm
    (Eventually.of_forall fun k => bs k i)
  have d (k : ℕ) (i) : ‖z i - X k i‖ ≤ e k :=
    le_of_tendsto ((hz i).sub tendsto_const_nhds).norm
      ((eventually_ge_atTop k).mono fun m hm => hdist k m hm i)
  have fix (i : Indice n) : f z i = z i := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := e₀.div_const 2
    rw [zero_div] at h
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub ((hz i).comp (tendsto_add_atTop_nat 1))).norm h
      (Eventually.of_forall fun k => ?_)
    change ‖f z i - X (k+1) i‖ ≤ e k / 2
    rw [Xs]
    exact hC _ _ bz (bs k) _ (he k) (d k) i
  refine ⟨z,⟨bz,funext fix⟩,?_⟩
  rintro w ⟨bw,fw⟩
  have hw := (velocidadDisco hR hB hC).2 w bw fw
  funext i
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hz i)).norm e₀
    (Eventually.of_forall fun k => hw k i)) (norm_nonneg _)

theorem discoComplejo : LeyDiscoC := by
  obtain ⟨hR,hT,h⟩ := bolaCerrada bajoPos altoPos
  refine ⟨_,_,hR,hT,?_⟩
  intro n x t hn hx ht
  obtain ⟨hB,hC⟩ := h hn (bandaLevanta hx) ht
  exact fijaCoordenadas hR hB hC

theorem picardC : LeyPicardC := by
  intro n x t hn hx ht
  obtain ⟨hR,_,h⟩ := bolaCerrada bajoPos altoPos
  obtain ⟨hB,hC⟩ := h hn (bandaLevanta hx) ht
  exact ⟨fijaCoordenadas hR hB hC,velocidadDisco hR hB hC⟩

end
end ReinasMomentos
