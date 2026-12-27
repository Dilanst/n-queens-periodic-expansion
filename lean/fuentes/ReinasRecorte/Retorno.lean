import ReinasRecorte.Sitios
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace ReinasRecorte
open ReinasInserta Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {κ ι : Type} {A : Finset κ} {f : Finset κ → ℝ}

theorem normaSitios_suma_finita (A : Finset κ) (J : Finset ι) (F : ι → Finset κ → ℝ) :
    normaSitios A (fun U => ∑ i ∈ J, F i U) ≤ ∑ i ∈ J, normaSitios A (F i) := by
  induction J using Finset.induction_on with
  | empty => simp [normaSitios,diferenciaActiva]
  | @insert i J hi ih =>
    simp_rw [sum_insert hi]
    exact (normaSitios_suma A _ _).trans (add_le_add le_rfl ih)

theorem normaSitios_monomio (A T : Finset κ) (v : ℝ) :
    normaSitios A (fun U => if T ⊆ U then v else 0) ≤ (2:ℝ)^T.card * |v| := by
  unfold normaSitios
  simp_rw [diferenciaZeta]
  by_cases ht : T ∈ A.powerset
  · rw [sum_eq_single_of_mem T ht]
    · simp
    · intro U _ hu; simp [Ne.symm hu]
  · rw [sum_eq_zero]
    · positivity
    · intro U hu
      have hn : T ≠ U := fun e => ht (e.symm ▸ hu)
      simp [hn]

theorem normaSitios_uno (A : Finset κ) : normaSitios A (fun _ => 1) ≤ 1 := by
  simpa using normaSitios_monomio A ∅ 1

theorem normaSitios_exp {B : ℝ} (hf : normaSitios A f ≤ B) :
    normaSitios A (fun U => Real.exp (f U)) ≤ Real.exp B := by
  let s := fun k : ℕ => fun U => ∑ i ∈ range k, f U^i / (i.factorial:ℝ)
  have he (x : ℝ) : Tendsto (fun k => ∑ i ∈ range k, x^i / (i.factorial:ℝ))
      atTop (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat
  have hl : Tendsto (fun k => normaSitios A (s k))
      atTop (𝓝 (normaSitios A (fun U => Real.exp (f U)))) :=
    normaSitios_limite (s:=s) (fun U _ => he (f U))
  apply le_of_tendsto_of_tendsto hl (he B)
  refine Eventually.of_forall fun k =>
    (normaSitios_suma_finita A (range k) (fun i U => f U^i / (i.factorial:ℝ))).trans ?_
  apply sum_le_sum
  intro i _
  have hp : normaSitios A (fun U => f U^i) ≤ B^i := by
    cases i with
    | zero => simpa using normaSitios_uno A
    | succ j => exact normaSitios_pot hf j
  simp_rw [div_eq_inv_mul]
  rw [normaSitios_escala, abs_of_pos (by positivity : 0 < (i.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Una prescripción se paga una vez por su propio soporte aunque se active en
muchas caras. El error E i puede depender a su vez de la cara activa. -/
theorem normaSitios_prescripciones (J : Finset ι) (π : ι → Finset κ)
    (E : ι → Finset κ → ℝ)
    (hf : ∀ U ⊆ A, f U = ∑ i ∈ J, if π i ⊆ U then E i U else 0) :
    normaSitios A f ≤ ∑ i ∈ J, (2:ℝ)^(π i).card * normaSitios A (E i) := by
  let b := fun i U => if π i ⊆ U then (1:ℝ) else 0
  have he (U : Finset κ) (hu : U ⊆ A) : f U = ∑ i ∈ J, b i U * E i U := by
    simp [hf U hu,b,ite_mul]
  rw [normaSitios_congr (f:=f) (g:=fun U => ∑ i ∈ J, b i U * E i U) he]
  apply (normaSitios_suma_finita A J (fun i U => b i U * E i U)).trans
  apply sum_le_sum
  intro i _
  apply (normaSitios_producto A (b i) (E i)).trans
  apply mul_le_mul_of_nonneg_right _ (normaSitios_nn A _)
  simpa only [abs_one,mul_one] using normaSitios_monomio A (π i) 1

/-- Reserva de media tasa tras el coste de las prescripciones y la división
por la normalización exp G. No se presupone positividad de Z. -/
theorem retornoPrescripciones {G R Z Zp : Finset κ → ℝ}
    (J : Finset ι) (π : ι → Finset κ) (E : ι → Finset κ → ℝ) (w : ι → ℝ)
    {B r c m P : ℝ}
    (hG : normaSitios A G ≤ B) (hR : normaSitios A R ≤ r)
    (hp : ∀ U ⊆ A, Zp U = Real.exp (G U) * (1 + R U))
    (hf : ∀ U ⊆ A, Z U - Zp U = ∑ i ∈ J, if π i ⊆ U then E i U else 0)
    (hE : ∀ i ∈ J, normaSitios A (E i) ≤ Real.exp (-c*m) * w i)
    (hP : ∑ i ∈ J, (2:ℝ)^(π i).card * w i ≤ Real.exp P)
    (hres : B + P ≤ c*m/2) (hrad : r + Real.exp (-c*m/2) ≤ 1/2) :
    (∀ U ⊆ A, 0 < Z U ∧ Z U = Real.exp (Real.log (Z U))) ∧
      normaSitios A (fun U => Real.log (Z U)) ≤ B + 2*(r + Real.exp (-c*m/2)) := by
  let Δ := fun U => Z U - Zp U
  have hΔ : normaSitios A Δ ≤ Real.exp (-c*m) * Real.exp P := by
    apply (normaSitios_prescripciones (f:=Δ) J π E hf).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hP (Real.exp_pos (-c*m)).le)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i hi) (by positivity)
  have hnorm : normaSitios A (fun U => Real.exp (-G U)) ≤ Real.exp B := by
    apply normaSitios_exp
    simpa using (normaSitios_escala A G (-1)).trans_le (by simpa using hG)
  let R' := fun U => R U + Real.exp (-G U) * Δ U
  have hnew : normaSitios A R' ≤ r + Real.exp (-c*m/2) := by
    apply (normaSitios_suma A R _).trans
    apply add_le_add hR
    apply (normaSitios_producto A _ Δ).trans
    apply (mul_le_mul hnorm hΔ (normaSitios_nn A _) (Real.exp_pos B).le).trans
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  refine logSitios hG hnew hrad ?_
  intro U hu
  dsimp only [R',Δ]
  rw [hp U hu,← add_assoc,mul_add,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  ring

/-- El último paso del mayorante de polímeros. La descomposición por
componentes inyecta las prescripciones de peso no nulo en las familias
de polímeros. Se admiten familias adicionales al tomar el mayorante. -/
theorem costeComponentes {γ : Type}
    (J : Finset ι) (π : ι → Finset κ) (w : ι → ℝ) (C : Finset γ)
    (comp : ι → Finset γ) (a : γ → ℝ) {P : ℝ}
    (hc : ∀ i ∈ J, comp i ⊆ C) (hi : Set.InjOn comp (↑J : Set ι))
    (ha : ∀ j ∈ C, 0 ≤ a j) (hp : ∑ j ∈ C, a j ≤ P)
    (hw : ∀ i ∈ J, (2:ℝ)^(π i).card * w i ≤ ∏ j ∈ comp i, a j) :
    ∑ i ∈ J, (2:ℝ)^(π i).card * w i ≤ Real.exp P := by
  calc
    _ ≤ ∑ X ∈ J.image comp, ∏ j ∈ X, a j := by
      rw [sum_image hi]
      exact sum_le_sum hw
    _ ≤ ∑ X ∈ C.powerset, ∏ j ∈ X, a j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro X hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact mem_powerset.mpr (hc i hi)
      · intro X hx _
        exact prod_nonneg fun j hj => ha j (mem_powerset.mp hx hj)
    _ ≤ _ := by
      rw [← prod_add_one]
      apply le_trans _ (Real.exp_le_exp.mpr hp)
      rw [Real.exp_sum]
      exact prod_le_prod (fun j hj => add_nonneg (ha j hj) zero_le_one)
        (fun j _ => Real.add_one_le_exp (a j))

/-- El tamaño h de una prescripción larga paga el exponente sin requerir
el desarrollo local fuera del rango corto. -/
theorem reservaLarga {e w c m h b : ℝ} (hw : 0 ≤ w) (hh : c*m ≤ h)
    (he : e ≤ Real.exp (b*h)*w) :
    e ≤ Real.exp (-c*m) * (Real.exp ((b+1)*h) * w) := by
  apply he.trans
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [Real.exp_le_exp]
  linarith


/-- Un uniforme sobre caras, aislado, pierde como máximo la potencia cinco. -/
theorem normaSitios_por_caras {δ : ℝ} (h : ∀ U ⊆ A, |f U| ≤ δ) :
    normaSitios A f ≤ (5:ℝ)^A.card * δ := by
  have hb : ∑ U ∈ A.powerset, (4:ℝ)^U.card = (5:ℝ)^A.card := by
    simpa [show (4:ℝ) + 1 = 5 by norm_num] using
      (binomioFijado (empty_subset A) (4:ℝ) 1)
  rw [← hb,sum_mul]
  apply sum_le_sum
  intro U hu
  have he : |diferenciaActiva f U| ≤ (2:ℝ)^U.card * δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hi : (2:ℝ)^U.card * δ = ∑ _V ∈ U.powerset, δ := by
      simp
    rw [hi]
    apply sum_le_sum
    intro V hv
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h V ((mem_powerset.mp hv).trans (mem_powerset.mp hu))
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^U.card)).trans_eq
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2 = 4 by norm_num]

/-- La pérdida de la cota por caras se alcanza en el error alternado. -/
theorem normaSitios_alternado (A : Finset κ) (δ : ℝ) :
    normaSitios A (fun U => (-1:ℝ)^U.card * δ) = (5:ℝ)^A.card * |δ| := by
  have hb : ∑ U ∈ A.powerset, (4:ℝ)^U.card = (5:ℝ)^A.card := by
    simpa [show (4:ℝ) + 1 = 5 by norm_num] using
      (binomioFijado (empty_subset A) (4:ℝ) 1)
  rw [← hb,sum_mul]
  apply sum_congr rfl
  intro U _
  have he : diferenciaActiva (fun V => (-1:ℝ)^V.card * δ) U =
      (2:ℝ)^U.card * ((-1:ℝ)^U.card * δ) := by
    calc
      _ = ∑ _V ∈ U.powerset, (-1:ℝ)^U.card * δ := by
        apply sum_congr rfl
        intro V hv
        dsimp only
        rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_card (mem_powerset.mp hv))]
      _ = _ := by simp
  rw [he,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc,← mul_pow,show (2:ℝ)*2 = 4 by norm_num]

end
end ReinasRecorte
