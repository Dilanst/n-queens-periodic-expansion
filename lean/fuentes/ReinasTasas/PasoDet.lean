import ReinasTasas.Base
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Variación del determinante al cambiar la máscara

La traza constante permite restar la identidad en la inversa de
ambos extremos. Se paga la suma absoluta de cambios en la matriz,
no el máximo por el número total de entradas. El paso de dimensión
se hace mediante un bloque identidad en las líneas retiradas.
-/

namespace ReinasTasas
open Matrix Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A B : Matrix ι ι ℝ}

theorem logTrazaPaso (h : A.PosSemidef) (hd : A.det ≠ 0) :
    Real.log A.det ≤ A.trace - (Fintype.card ι : ℝ) := by
  have ht : A.trace = ∑ i, h.1.eigenvalues i := by
    conv_lhs => rw [h.1.spectral_theorem, Matrix.trace_mul_cycle]
    rw [h.1.eigenvectorUnitary.property.1, Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have he : A.det = ∏ i, h.1.eigenvalues i := h.1.det_eq_prod_eigenvalues
  rw [he] at hd
  have hp (i : ι) : 0 < h.1.eigenvalues i :=
    (h.eigenvalues_nonneg i).lt_of_ne (prod_ne_zero_iff.mp hd i (mem_univ _)).symm
  rw [he,ht,Real.log_prod univ h.1.eigenvalues (fun i _ => (hp i).ne')]
  calc
    _ ≤ ∑ i, (h.1.eigenvalues i - 1) :=
      sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hp i)
    _ = _ := by rw [sum_sub_distrib]; simp

theorem tangentePaso (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hda : A.det ≠ 0) (hdb : B.det ≠ 0) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * (B-A)).trace := by
  let S := ha.inv.sqrt
  have hs : Sᴴ = S := ha.inv.posSemidef_sqrt.1
  have hs2 : S * S = A⁻¹ := ha.inv.sqrt_mul_self
  have hp := hb.conjTranspose_mul_mul_same S
  rw [hs] at hp
  have he : (S * B * S).det = B.det / A.det := by
    rw [Matrix.det_mul_right_comm,hs2,Matrix.det_mul]
    refine (eq_div_iff hda).mpr ?_
    rw [mul_right_comm,Matrix.det_nonsing_inv_mul_det _ hda.isUnit,one_mul]
  have hu := logTrazaPaso hp (by rw [he]; exact div_ne_zero hdb hda)
  rw [he,Real.log_div hdb hda,Matrix.trace_mul_cycle,hs2] at hu
  rw [mul_sub,Matrix.nonsing_inv_mul _ hda.isUnit,Matrix.trace_sub,Matrix.trace_one]
  exact hu

theorem cotaTangentePaso {δ : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hda : A.det ≠ 0) (hdb : B.det ≠ 0) (ht : A.trace = B.trace)
    (hi : ∀ i j, |(1 - A⁻¹) i j| ≤ δ) :
    Real.log B.det - Real.log A.det ≤ δ * ∑ i, ∑ j, |(B-A) i j| := by
  have he : (A⁻¹ * (B-A)).trace = ((1-A⁻¹) * (A-B)).trace := by
    rw [sub_mul,one_mul,Matrix.trace_sub,Matrix.trace_sub,ht,sub_self,
      zero_sub,← Matrix.trace_neg,← Matrix.mul_neg,neg_sub]
  apply (tangentePaso ha hb hda hdb).trans
  rw [he,Matrix.trace, sum_comm (f := fun i j => |(B-A) i j|), mul_sum]
  apply sum_le_sum
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,mul_sum]
  apply sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul,Matrix.sub_apply A B,Matrix.sub_apply B A,abs_sub_comm (A j i)]
  exact mul_le_mul_of_nonneg_right (hi i j) (abs_nonneg _)

theorem logLunoPaso {δ : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hda : A.det ≠ 0) (hdb : B.det ≠ 0) (ht : A.trace = B.trace)
    (hi : ∀ i j, |(1 - A⁻¹) i j| ≤ δ) (hj : ∀ i j, |(1 - B⁻¹) i j| ≤ δ) :
    |Real.log B.det - Real.log A.det| ≤ δ * ∑ i, ∑ j, |(B-A) i j| := by
  have hu := cotaTangentePaso hb ha hdb hda ht.symm hj
  simp only [Matrix.sub_apply,abs_sub_comm (A _ _) (B _ _)] at hu
  refine abs_le.mpr ⟨?_,cotaTangentePaso ha hb hda hdb ht hi⟩
  rw [neg_le,neg_sub]
  simpa only [Matrix.sub_apply] using hu

/-- Se añade la identidad en cualquier conjunto de líneas suprimidas. -/
def repuestaPaso (A : Matrix ι ι ℝ) (κ : Type) [DecidableEq κ] :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks A 0 0 1

theorem repuestaControl {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : A.PosSemidef) (hda : A.det ≠ 0)
    (hi : ∀ i j, |(1 - A⁻¹) i j| ≤ δ) :
    let D := repuestaPaso A κ
    D.PosSemidef ∧ D.det = A.det ∧ D.trace = A.trace + (Fintype.card κ:ℝ) ∧
    ∀ i j, |(1 - D⁻¹) i j| ≤ δ := by
  let D := repuestaPaso A κ
  have hid : D⁻¹ = repuestaPaso A⁻¹ κ := by
    apply Matrix.inv_eq_left_inv
    simp only [D,repuestaPaso,Matrix.fromBlocks_multiply,
      Matrix.nonsing_inv_mul _ hda.isUnit, Matrix.mul_zero, Matrix.zero_mul,add_zero,zero_add,
      Matrix.mul_one,Matrix.fromBlocks_one]
  refine ⟨?_,?_,?_,?_⟩
  · haveI : Invertible (1 : Matrix κ κ ℝ) := invertibleOne
    have h := Matrix.PosSemidef.fromBlocks₂₂ A (0 : Matrix ι κ ℝ)
      (Matrix.PosDef.one (n := κ))
    simpa only [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,sub_zero,repuestaPaso] using
      h.mpr (by simpa using ha)
  · rw [repuestaPaso,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  · simp [repuestaPaso,Matrix.trace,Fintype.sum_sum_type]
  · change ∀ i j, |(1-D⁻¹) i j| ≤ δ
    rw [hid]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [repuestaPaso,Matrix.sub_apply,Matrix.one_apply] using hi i j
      | inr j => simpa [repuestaPaso,Matrix.sub_apply,Matrix.one_apply] using hδ
    | inr i =>
      cases j <;> simpa [repuestaPaso,Matrix.sub_apply,Matrix.one_apply] using hδ

/-- Comparación en dimensiones distintas. La equivalencia se puede
elegir de modo que respete todas las etiquetas físicas. -/
theorem logCambioTamano {D : Matrix μ μ ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : A.PosDef) (hd : D.PosDef)
    (hta : A.trace = (Fintype.card ι:ℝ)+1)
    (htd : D.trace = (Fintype.card μ:ℝ)+1)
    (hia : ∀ i j, |(1 - A⁻¹) i j| ≤ δ) (hid : ∀ i j, |(1 - D⁻¹) i j| ≤ δ)
    (e : (ι ⊕ κ) ≃ μ) :
    |Real.log D.det - Real.log A.det| ≤
      δ * ∑ i, ∑ j, |(D.submatrix e e - repuestaPaso A κ) i j| := by
  obtain ⟨hp,he,ht,hi⟩ := repuestaControl (κ := κ) hδ ha.posSemidef ha.det_pos.ne' hia
  have he' : (D.submatrix e e).det = D.det := Matrix.det_submatrix_equiv_self e D
  have ht' : (D.submatrix e e).trace = D.trace := e.sum_comp (fun i => D i i)
  have ht₀ : (repuestaPaso A κ).trace = (D.submatrix e e).trace := by
    rw [ht,ht',hta,htd,← Fintype.card_congr e,Fintype.card_sum,Nat.cast_add]
    ring
  have hu : ∀ i j, |(1 - (D.submatrix e e)⁻¹) i j| ≤ δ := by
    intro i j
    simpa only [Matrix.inv_submatrix_equiv,Matrix.sub_apply,Matrix.submatrix_apply,
      Matrix.one_apply,e.apply_eq_iff_eq] using hid (e i) (e j)
  have hv := logLunoPaso hp (hd.posSemidef.submatrix e)
    (he.trans_ne ha.det_pos.ne') (he'.trans_ne hd.det_pos.ne') ht₀ hi hu
  rwa [he,he'] at hv

end
end ReinasTasas

namespace ReinasTasas
open Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t : ℕ}

def wPaso (n : ℕ) (L : Finset ℕ) : Matrix (Fin L.card) (Fin L.card) ℝ :=
  Matrix.of (corregida (inc n L) (puntoEscala n L 0) (polar n L))

def RegularPaso (n : ℕ) (L : Finset ℕ) (K : ℝ) : Prop :=
  (wPaso n L).PosDef ∧ (wPaso n L).trace = (L.card:ℝ)+1 ∧
  ∀ i j, |(1 - (wPaso n L)⁻¹) i j| ≤ K/n

theorem regularPaso {M b c γ : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hc : 0 < c) (hg : 0 < γ) (hg1 : γ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ), t < n → b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) →
    ∀ z, ParcialLegal π t z → ∀ q, ReinasTrayecto.Perfil π t z q M c γ →
      RegularPaso n (vivas π t z) K := by
  obtain ⟨ε,N,_,hN⟩ := ReinasMascara.epsilonUniforme hM hb hc hg hg1
  let g := ReinasMascara.pleno c γ / 2
  let H := 2*(M/b)+1/b
  let A := (costeInversaLocal (min g 1) H + 1) * H
  have hg' : 0 < g := by unfold g ReinasMascara.pleno; positivity
  have hH : 0 < H := by unfold H; positivity
  refine ⟨|A|+1/b,by positivity,N,?_⟩
  intro n hn hp π t ht hm z hz q hq
  have hpre := padreReal ht.le hz hm hq
  have hreg := ReinasMascara.puente hp hM hb hg hg1 hpre
  have hδ : 0 ≤ (M/b)/(n:ℝ) := by positivity
  have hband := ReinasMascara.bandaPadre hδ hc hg hreg
  obtain ⟨_,hε,hctrl⟩ := hN n hn hp
  obtain ⟨hx,_,hB⟩ := comparaPoisson hδ hε hreg.pos hband ((hctrl (seis π t z) hpre).1)
  let L := vivas π t z
  have hs : 0 < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have hS : ∑ k, polar n L k ^ 2 = 2*((n-t:ℕ):ℝ) := fq_polarCuad ht.le hz
  have hSp : 0 < ∑ k, polar n L k ^ 2 := by rw [hS]; positivity
  have hsmall : 1/(2*((n-t:ℕ):ℝ)) ≤ (1/b)/n := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm,hs]
  refine ⟨?_,?_,?_⟩
  · constructor
    · ext i j
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_apply]
      exact fp_simetrica _ _ _ j i
    · intro v hv
      have hu := coercivaBrecha hg' (fq_nula n L) hSp.ne' hB.gap v
      have hv' : ∃ i, v i ≠ 0 := by
        by_contra! hh
        exact hv (funext hh)
      obtain ⟨i,hi⟩ := hv'
      have hh : 0 < ∑ j, v j ^ 2 :=
        sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
      have he : star v = v := by ext j; simp
      rw [he]
      simp only [Matrix.mulVec,dotProduct,mul_sum,← mul_assoc]
      exact (mul_pos (lt_min hg' one_pos) hh).trans_le hu
  · have hd (i : Fin L.card) :
        wPaso n L i i = 1 + (polar n L i)^2 / (∑ k, polar n L k ^ 2) := by
      have he : ReinasMascara.cruce (inc n L) univ (puntoEscala n L 0) i i = 1 := by
        have hi : ReinasMascara.margen (inc n L) univ (puntoEscala n L 0) i = 1 :=
          hx.eq i (mem_univ _)
        simpa only [ReinasMascara.cruce,ReinasMascara.margen,and_self] using hi
      rw [wPaso,Matrix.of_apply,corregida,he,sq]
    change (∑ i, wPaso n L i i) = (L.card:ℝ)+1
    rw [sum_congr rfl (fun i _ => hd i),sum_add_distrib,← sum_div,div_self hSp.ne']
    simp
  · have hτ : 2*((M/b)/(n:ℝ)) + 1/(2*((n-t:ℕ):ℝ)) ≤ H/n := by
      unfold H
      rw [add_div,mul_div_assoc]
      exact add_le_add le_rfl hsmall
    have hu := campoDesdeBanda ht hz hg' (mul_nonneg (by norm_num) hδ) hτ hx hB
    have hw : matrizW n L (masaPoisson n L) = wPaso n L := by
      ext i j
      simp only [matrizW,wPaso,masaPoisson,fp_pesoEnumera,Matrix.of_apply]
    intro i j
    have hh : |(1-(matrizW n L (masaPoisson n L))⁻¹ + matrizPi n L) i j| ≤ A/n := hu i j
    rw [hw,Matrix.add_apply] at hh
    have hpi : |matrizPi n L i j| ≤ (1/b)/n := by
      change |polar n L i * polar n L j / (∑ k, polar n L k ^ 2)| ≤ _
      rw [hS,abs_div,abs_mul,abs_of_pos (show 0 < 2*((n-t:ℕ):ℝ) by positivity)]
      refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hsmall
      exact (mul_le_mul (fq_polarVal n L i).1 (fq_polarVal n L j).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hA : A/(n:ℝ) ≤ |A|/n := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    rw [add_div]
    rw [abs_le] at hh hpi ⊢
    constructor <;> linarith only [hh.1,hh.2,hpi.1,hpi.2,hA]

end
end ReinasTasas

