import ReinasOperador.EnunciadosHilbertIntegral
import ReinasOperador.Cruces

namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set MeasureTheory

/-- Dualidad de la variación L¹ con un representante uniformemente acotado. -/
theorem variacionIntegral : LeyVariacionIntegral := by
  intro ι E _ _ _ N μ R h x x' η hη f v C hf hC hsup
  obtain ⟨hi', he'⟩ := h.par x' f v hf
  obtain ⟨hi, he⟩ := h.par x f v hf
  rw [map_sub, LinearMap.sub_apply, he', he, ← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  have hcol := ((h.columna x').sub (h.columna x)).abs
  calc
    _ ≤ ∫ y, |N.H y x' - N.H y x| * C ∂μ := by
      apply integral_mono (hi'.sub hi).abs (hcol.mul_const C)
      intro y
      change |N.H y x' * f y - N.H y x * f y| ≤ |N.H y x' - N.H y x| * C
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hsup y) (abs_nonneg _)
    _ ≤ η * C := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hη hC

/-- La norma al cuadrado se calcula emparejando una columna consigo misma. -/
theorem cotaIntegral : LeyCotaIntegral := by
  intro ι E _ _ _ N μ _ R A B m hs hq h hH hm hB hB2 x
  obtain ⟨hi, he⟩ := h.par x _ _ (hs.2.1 x)
  rw [hq, innerₗ_apply, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) hB).mp
  calc
    _ = ∫ y, N.H y x * N.H y x ∂μ := he
    _ ≤ ∫ _ : ι, A^2 ∂μ := by
      apply integral_mono hi (integrable_const _)
      intro y
      change N.H y x * N.H y x ≤ A^2
      rw [← pow_two, ← sq_abs (N.H y x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hH y x) 2
    _ = μ.real univ * A^2 := by rw [integral_const, smul_eq_mul]
    _ ≤ m * A^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ ≤ B^2 := hB2

/-- Una franja aporta a lo sumo 4Δ. En cada hoja hay como máximo ocho
franjas. La variación regular usa únicamente la masa total. -/
theorem saltoIntegralCon (saltoH0 : LeySalto) : LeySaltoIntegral := by
  classical
  intro μ _ P M hi hM hμ i s t hs ht
  let Δ := |t-s|
  have hΔ : 0 ≤ Δ := abs_nonneg _
  have hM0 := hM.1
  let cortes (j : Fin 6) := esquinas i j s ∪ esquinas i j t
  let χ (j : Fin 6) (u : ℝ) : Linea → ℝ := (franja j u (2*Δ)).indicator (fun _ => 1)
  let hoja (j : Fin 6) (y : Linea) := ∑ u ∈ cortes j, χ j u y
  let total (y : Linea) := ∑ j : Fin 6, hoja j y
  have med (j : Fin 6) (u : ℝ) : MeasurableSet (franja j u (2*Δ)) := by
    have h1 : MeasurableSet {y : Linea | y.1 = j} :=
      (measurableSet_singleton j).preimage measurable_fst
    have h2 : MeasurableSet {y : Linea | |y.2-u| ≤ 2*Δ} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub_const u))
        measurable_const
    exact h1.inter h2
  have iχ (j : Fin 6) (u : ℝ) : Integrable (χ j u) μ :=
    (integrable_const (1:ℝ)).indicator (med j u)
  have ih (j : Fin 6) : Integrable (hoja j) μ :=
    integrable_finset_sum (cortes j) (f := χ j) (fun u _ => iχ j u)
  have itot : Integrable total μ :=
    integrable_finset_sum Finset.univ (f := hoja) (fun j _ => ih j)
  have cuenta (j : Fin 6) (v : ℝ) : (esquinas i j v).card ≤ 4 := by
    unfold esquinas
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (Finset.card_insert_le _ _).trans (by simp)
  have integralHoja (j : Fin 6) : (∫ y, hoja j y ∂μ) ≤ 8 * (4*Δ) := by
    have hc : (cortes j).card ≤ 8 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (cuenta j s) (cuenta j t))
    unfold hoja
    rw [integral_finset_sum (cortes j) (f := χ j) (fun u _ => iχ j u)]
    calc
      _ ≤ ∑ _u ∈ cortes j, 4*Δ := by
        refine Finset.sum_le_sum ?_
        intro u _
        unfold χ
        rw [integral_indicator_const _ (med j u), smul_eq_mul, mul_one]
        exact (hμ.banda j u (2*Δ) (by positivity)).trans (by linarith)
      _ = ((cortes j).card:ℝ) * (4*Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * (4*Δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have integralTotal : (∫ y, total y ∂μ) ≤ 6 * (8 * (4*Δ)) := by
    unfold total
    rw [integral_finset_sum Finset.univ (f := hoja) (fun j _ => ih j)]
    calc
      _ ≤ ∑ _j : Fin 6, 8 * (4*Δ) := Finset.sum_le_sum fun j _ => integralHoja j
      _ = 6 * (8 * (4*Δ)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have domina (y : Linea) :
      |Hfis P y (i,t) - Hfis P y (i,s)| ≤ M*Δ + 2*M*total y := by
    rcases y with ⟨j,z⟩
    have pos (k : Fin 6) (_ : k ∈ Finset.univ) : 0 ≤ hoja k (j,z) := by
      refine Finset.sum_nonneg ?_
      intro u _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hle : hoja j (j,z) ≤ total (j,z) :=
      Finset.single_le_sum (f := fun k => hoja k (j,z)) pos (Finset.mem_univ j)
    have hχ (u : ℝ) : χ j u (j,z) = if |z-u| ≤ 2*|t-s| then 1 else 0 := by
      simp [χ, franja, Δ, Set.indicator]
    rw [simetria P (j,z) (i,t), simetria P (j,z) (i,s)]
    apply (saltoH0 hM i j s t z hs ht).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hoja, cortes, hχ] using hle
  calc
    _ ≤ ∫ y, M*Δ + 2*M*total y ∂μ :=
      integral_mono ((hi (i,t)).sub (hi (i,s))).abs
        ((integrable_const _).add (itot.const_mul (2*M))) domina
    _ = μ.real univ * (M*Δ) + 2*M * (∫ y, total y ∂μ) := by
      rw [integral_add (integrable_const _) (itot.const_mul (2*M)), integral_const,
        smul_eq_mul, integral_const_mul]
    _ ≤ 6 * (M*Δ) + 2*M * (6 * (8 * (4*Δ))) :=
      add_le_add (mul_le_mul_of_nonneg_right hμ.total (by positivity))
        (mul_le_mul_of_nonneg_left integralTotal (by positivity))
    _ = 390 * M * |t-s| := by unfold Δ; ring

theorem variacionFisicaCon (saltoH0 : LeySalto) : LeyVariacionFisica := by
  intro E _ _ N μ _ R P M hp he hM hμ i s t hs ht
  apply variacionIntegral N μ hp
  have hi := hp.columna
  rw [he] at hi ⊢
  exact saltoIntegralCon saltoH0 μ hi hM hμ i s t hs ht

end ReinasOperador
