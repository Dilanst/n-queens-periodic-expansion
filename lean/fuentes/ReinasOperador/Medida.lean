import ReinasOperador.EnunciadosMedida

namespace ReinasOperador
open Set MeasureTheory
open scoped ENNReal

theorem masaUna : LeyMasaUna := by
  intro j
  have hm : Measurable (Prod.mk j : ℝ → Linea) := measurable_const.prodMk measurable_id
  have ha : 0 < anchoHoja j := by unfold anchoHoja; split <;> norm_num
  unfold medidaHoja simple escHoja
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ,intervalo,Real.volume_Ioc,finHoja,add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]

theorem masaTab : LeyMasa := by
  have total : tab univ = 6 := by
    rw [tab,Measure.finset_sum_apply]
    simp [show ∀ j, medidaHoja j univ = 1 from masaUna]
  refine ⟨total,?_,?_⟩
  · simp [measureReal_def,total]
  intro j u r hr
  have h1 : MeasurableSet {y : Linea | y.1 = j} :=
      (measurableSet_singleton j).preimage measurable_fst
  have h2 : MeasurableSet {y : Linea | |y.2-u| ≤ r} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub_const u)) measurable_const
  have hset : MeasurableSet (franja j u r) := h1.inter h2
  have hf : tab (franja j u r) ≤ ENNReal.ofReal (2*r) := by
    rw [tab,Measure.finset_sum_apply, Finset.sum_eq_single j]
    · have hm : Measurable (Prod.mk j : ℝ → Linea) := measurable_const.prodMk measurable_id
      have ha : 1 ≤ anchoHoja j := by unfold anchoHoja; split <;> norm_num
      have hle : escHoja j ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_iff₀ (by linarith : 0 < anchoHoja j)).mpr (by simpa using ha))
      rw [medidaHoja,Measure.smul_apply,smul_eq_mul,simple, Measure.map_apply hm hset]
      apply (mul_le_of_le_one_left (zero_le _) hle).trans
      have hsub : Prod.mk j ⁻¹' franja j u r ⊆ Icc (u-r) (u+r) := by
        intro z hz
        have hh : |z-u| ≤ r := hz.2
        rw [abs_le] at hh
        constructor <;> linarith
      apply (measure_mono hsub).trans
      apply (Measure.restrict_le_self (μ:=volume) (s:=intervalo j) _).trans
      rw [Real.volume_Icc,show u+r-(u-r)=2*r by ring]
    · intro i _ hi
      have hm : Measurable (Prod.mk i : ℝ → Linea) := measurable_const.prodMk measurable_id
      have he : Prod.mk i ⁻¹' franja j u r = ∅ := by
        ext z; simp [franja,hi]
      rw [medidaHoja,Measure.smul_apply,simple, Measure.map_apply hm hset,he,measure_empty,smul_zero]
    · simp
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans
    (ENNReal.toReal_ofReal (by positivity)).le

theorem integralTab : LeyIntegralTab := by
  intro f hf
  have hh : ∀ i ∈ (Finset.univ : Finset (Fin 6)), Integrable f (medidaHoja i) :=
    integrable_finset_sum_measure.mp hf
  have ha (i : Fin 6) : 0 < anchoHoja i := by unfold anchoHoja; split <;> norm_num
  have hg (i : Fin 6) : Integrable f (simple i) := by
    have ht := ha i
    exact (integrable_smul_measure (c:=escHoja i)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp
      (hh i (Finset.mem_univ _))
  have hm (i : Fin 6) : Measurable (Prod.mk i : ℝ → Linea) := measurable_const.prodMk measurable_id
  have hl (i : Fin 6) : origenHoja i ≤ finHoja i := le_add_of_nonneg_right (ha i).le
  constructor
  · intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hl j)]
    exact (hg j).comp_aemeasurable (hm j).aemeasurable
  · rw [tab,integral_finset_sum_measure hh]
    refine Finset.sum_congr rfl ?_
    intro i _
    have ht := ha i
    rw [intervalIntegral.integral_of_le (hl i),medidaHoja,integral_smul_measure,escHoja,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hmap := hg i
    unfold simple at *
    rw [integral_map (hm i).aemeasurable hmap.aestronglyMeasurable]
    rfl
end ReinasOperador
