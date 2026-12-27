import ReinasInserta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ReinasRecorte
open ReinasInserta Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {κ : Type} {A : Finset κ} {f g : Finset κ → ℝ}

/-- Norma real del álgebra de activación sobre la máscara fija A. -/
def normaSitios (A : Finset κ) (f : Finset κ → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva f U|

theorem normaSitios_nn (A : Finset κ) (f : Finset κ → ℝ) : 0 ≤ normaSitios A f := by
  unfold normaSitios
  exact sum_nonneg fun _ _ => by positivity

theorem evaluaSitios (f : Finset κ → ℝ) {Y : Finset κ} (hy : Y ⊆ A) :
    |f Y| ≤ normaSitios A f := by
  calc
    _ = |∑ U ∈ A.powerset, if U ⊆ Y then diferenciaActiva f U else 0| := by
      rw [← extiendeActiva hy,invierteActiva]
    _ ≤ _ := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro U _
      split
      · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
      · rw [abs_zero]; positivity

theorem normaSitios_suma (A : Finset κ) (f g : Finset κ → ℝ) :
    normaSitios A (fun W => f W + g W) ≤ normaSitios A f + normaSitios A g := by
  unfold normaSitios
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro W _
  simp only [diferenciaActiva,mul_add,sum_add_distrib]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem normaSitios_escala (A : Finset κ) (f : Finset κ → ℝ) (r : ℝ) :
    normaSitios A (fun W => r*f W) = |r| * normaSitios A f := by
  unfold normaSitios
  rw [mul_sum]
  apply sum_congr rfl
  intro W _
  have he : diferenciaActiva (fun U => r*f U) W = r*diferenciaActiva f W := by
    unfold diferenciaActiva
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,abs_mul]; ring

theorem diferenciaZeta {W T : Finset κ} (v : ℝ) :
    diferenciaActiva (fun U => if T ⊆ U then v else 0) W =
      if T = W then v else 0 := by
  unfold diferenciaActiva
  by_cases hs : T ⊆ W
  · have h := congrArg (fun x : ℝ => x * v) (binomioFijado hs 1 (-1))
    simp only [one_pow,one_mul,sum_mul,ite_mul,zero_mul,add_neg_cancel] at h
    simp only [mul_ite,mul_zero]
    rw [h]
    by_cases he : T = W
    · simp [he]
    · have hw := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
      simp [he,zero_pow (show W.card-T.card ≠ 0 by omega)]
  · rw [if_neg (fun h : T = W => hs (by rw [h]))]
    exact sum_eq_zero fun U hU => by
      dsimp only
      rw [if_neg (fun h : T ⊆ U => hs (h.trans (mem_powerset.mp hU))),mul_zero]

theorem productosSitios (f g : Finset κ → ℝ) {W : Finset κ} (hW : W ⊆ A) :
    diferenciaActiva (fun Y => f Y * g Y) W =
      ∑ U ∈ A.powerset, ∑ V ∈ A.powerset, if U ∪ V = W then
        diferenciaActiva f U * diferenciaActiva g V else 0 := by
  let c := fun U V => diferenciaActiva f U * diferenciaActiva g V
  have he (Y : Finset κ) (hy : Y ⊆ A) :
      f Y * g Y = ∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        if U ∪ V ⊆ Y then c U V else 0 := by
    conv => lhs; rw [← invierteActiva f Y,← invierteActiva g Y,
      extiendeActiva hy,extiendeActiva hy,sum_mul]
    apply sum_congr rfl
    intro U _
    rw [mul_sum]
    apply sum_congr rfl
    intro V _
    by_cases hu : U ⊆ Y <;> by_cases hv : V ⊆ Y <;> simp [union_subset_iff,hu,hv,c]
  calc
    _ = ∑ Y ∈ W.powerset, ∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        (-1:ℝ)^(W.card-Y.card) * (if U ∪ V ⊆ Y then c U V else 0) := by
          apply sum_congr rfl
          intro Y hy
          dsimp only
          rw [he Y ((mem_powerset.mp hy).trans hW)]
          simp_rw [mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      exact sum_congr rfl fun V _ => diferenciaZeta (W:=W) (T:=U ∪ V) (c U V)

theorem normaSitios_producto (A : Finset κ) (f g : Finset κ → ℝ) :
    normaSitios A (fun W => f W * g W) ≤ normaSitios A f * normaSitios A g := by
  unfold normaSitios
  calc
    _ ≤ ∑ W ∈ A.powerset, ∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        (2:ℝ)^W.card * |if U ∪ V = W then
          diferenciaActiva f U * diferenciaActiva g V else 0| := by
        apply sum_le_sum
        intro W hW
        rw [productosSitios f g (mem_powerset.mp hW)]
        apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
          0 ≤ (2:ℝ)^W.card)).trans
        rw [mul_sum]
        apply sum_le_sum
        intro U _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro U hU
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro V hV
      have hs := union_subset (mem_powerset.mp hU) (mem_powerset.mp hV)
      rw [sum_eq_single_of_mem (U ∪ V) (mem_powerset.mpr hs)]
      · rw [if_pos rfl, abs_mul]
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_union_le U V)
        rw [pow_add] at h
        exact (mul_le_mul_of_nonneg_right h (by positivity :
          0 ≤ |diferenciaActiva f U| * |diferenciaActiva g V|)).trans_eq (by ring)
      · intro W _ hw
        simp [Ne.symm hw]

theorem normaSitios_congr (h : ∀ U ⊆ A, f U = g U) :
    normaSitios A f = normaSitios A g := by
  apply sum_congr rfl
  intro U hu
  have he : diferenciaActiva f U = diferenciaActiva g U := by
    apply sum_congr rfl
    intro V hv
    rw [h V ((mem_powerset.mp hv).trans (mem_powerset.mp hu))]
  rw [he]

theorem normaSitios_limite {s : ℕ → Finset κ → ℝ}
    (h : ∀ U ⊆ A, Tendsto (fun k => s k U) atTop (𝓝 (f U))) :
    Tendsto (fun k => normaSitios A (s k)) atTop (𝓝 (normaSitios A f)) := by
  unfold normaSitios
  apply tendsto_finset_sum
  intro U hu
  apply tendsto_const_nhds.mul
  apply Tendsto.abs
  unfold diferenciaActiva
  apply tendsto_finset_sum
  intro V hv
  exact tendsto_const_nhds.mul (h V ((mem_powerset.mp hv).trans (mem_powerset.mp hu)))

theorem normaSitios_pot {δ : ℝ} (hf : normaSitios A f ≤ δ) (k : ℕ) :
    normaSitios A (fun U => f U ^ (k+1)) ≤ δ ^ (k+1) := by
  have hδ := (normaSitios_nn A f).trans hf
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ _ (k+1)]
    exact (normaSitios_producto A _ _).trans
      (mul_le_mul ih hf (normaSitios_nn _ _) (by positivity))

theorem normaSitios_parcial {δ : ℝ} (hf : normaSitios A f ≤ δ)
    (hδ : δ ≤ 1/2) (n : ℕ) :
    normaSitios A (fun U => ∑ i ∈ range n, f U^(i+1) / ((i:ℝ)+1)) ≤
      2*δ*(1-(1/2:ℝ)^n) := by
  have hp := (normaSitios_nn A f).trans hf
  induction n with
  | zero => simp [normaSitios,diferenciaActiva]
  | succ n ih =>
    simp_rw [sum_range_succ]
    apply (normaSitios_suma A _ _).trans
    have h1 : normaSitios A (fun U => f U^(n+1) / ((n:ℝ)+1)) ≤ (1/2:ℝ)^n * δ := by
      simp_rw [div_eq_inv_mul _ ((n:ℝ)+1)]
      rw [normaSitios_escala, abs_of_pos (by positivity : 0 < ((n:ℝ)+1)⁻¹)]
      apply (mul_le_of_le_one_left (normaSitios_nn _ _)
        (inv_le_one_of_one_le₀ (by simp : (1:ℝ) ≤ n+1))).trans
      apply (normaSitios_pot hf n).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hδ n) hp
    exact (add_le_add ih h1).trans_eq (by rw [pow_succ]; ring)

theorem normaSitios_log {δ : ℝ} (hf : normaSitios A f ≤ δ) (hδ : δ ≤ 1/2) :
    normaSitios A (fun U => Real.log (1 + f U)) ≤ 2*δ := by
  have hp := (normaSitios_nn _ _).trans hf
  have hn : normaSitios A (fun U => -f U) ≤ δ := by
    simpa using (normaSitios_escala A f (-1)).trans_le (by simpa using hf)
  let s := fun k : ℕ => fun U => ∑ i ∈ range k, (-f U)^(i+1) / ((i:ℝ)+1)
  have hlim (U : Finset κ) (hu : U ⊆ A) :
      Tendsto (fun k => s k U) atTop (𝓝 (-Real.log (1+f U))) := by
    have h : |-f U| < 1 := ((evaluaSitios (fun U => -f U) hu).trans
      (hn.trans hδ)).trans_lt (by norm_num)
    simpa only [sub_neg_eq_add] using
      (Real.hasSum_pow_div_log_of_abs_lt_one h).tendsto_sum_nat
  have hbound : normaSitios A (fun U => -Real.log (1+f U)) ≤ 2*δ := by
    apply le_of_tendsto (normaSitios_limite (s:=s) hlim)
    refine Eventually.of_forall fun k => (normaSitios_parcial hn hδ k).trans ?_
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  simpa using ((normaSitios_escala A (fun U => -Real.log (1+f U)) (-1)).trans_le
    (by simpa using hbound))

/-- Coste del retorno al logaritmo físico simultáneamente en todas las caras. -/
theorem logSitios {G R Z : Finset κ → ℝ} {B δ : ℝ}
    (hG : normaSitios A G ≤ B) (hR : normaSitios A R ≤ δ) (hδ : δ ≤ 1/2)
    (hz : ∀ U ⊆ A, Z U = Real.exp (G U) * (1 + R U)) :
    (∀ U ⊆ A, 0 < Z U ∧ Z U = Real.exp (Real.log (Z U))) ∧
      normaSitios A (fun U => Real.log (Z U)) ≤ B + 2*δ := by
  have hp (U : Finset κ) (hu : U ⊆ A) : 0 < 1 + R U := by
    have h := (abs_le.mp ((evaluaSitios R hu).trans (hR.trans hδ))).1
    linarith
  constructor
  · intro U hu
    have h : 0 < Z U := (hz U hu).symm ▸ mul_pos (Real.exp_pos _) (hp U hu)
    exact ⟨h,(Real.exp_log h).symm⟩
  · have he (U : Finset κ) (hu : U ⊆ A) :
        Real.log (Z U) = G U + Real.log (1+R U) := by
      rw [hz U hu, Real.log_mul (Real.exp_pos _).ne' (hp U hu).ne',Real.log_exp]
    rw [normaSitios_congr (f:=fun U => Real.log (Z U))
      (g:=fun U => G U + Real.log (1+R U)) he]
    exact (normaSitios_suma A _ _).trans (add_le_add hG (normaSitios_log hR hδ))

end
end ReinasRecorte

