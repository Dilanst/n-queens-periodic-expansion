import ReinasFormulas.Comun
import Mathlib.Analysis.Matrix

/-! # La mayor suma por filas y el paso del lado n al lado 2n

La norma de una matriz es la mayor suma por filas en valor absoluto. El operador J (`md_J`) lee en cada línea
del lado 2n su línea madre del lado n. Una familia de matrices M está en la clase `lz_Cl M n z` si las de los
lados n y 2n tienen norma a lo sumo z y M(2n) J − J M(n) tiene norma a lo sumo z/n. La clase se cierra por
sumas, productos y múltiplos, con constantes explícitas que no dependen de n. -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

/-! ## 1. La norma -/

section Norma
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem lz_norma {M : Matrix α β ℝ} {A : ℝ} (hA : 0 ≤ A) : ‖M‖ ≤ A ↔ ∀ a, ∑ b, |M a b| ≤ A := by
  lift A to NNReal using hA
  rw [Matrix.linfty_opNorm_def,NNReal.coe_le_coe,Finset.sup_le_iff]
  refine ⟨fun h a => ?_,fun h a _ => ?_⟩
  · have := NNReal.coe_le_coe.mpr (h a (mem_univ a))
    simpa only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs] using this
  · rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs] using h a

theorem lz_fila (M : Matrix α β ℝ) (a : α) : ∑ b, |M a b| ≤ ‖M‖ := (lz_norma (norm_nonneg M)).mp le_rfl a

theorem lz_porNorma (M : Matrix α β ℝ) (M' : Matrix β γ ℝ) : ‖M * M'‖ ≤ ‖M‖ * ‖M'‖ :=
  Matrix.linfty_opNorm_mul M M'

theorem lz_escalaNorma (c : ℝ) (M : Matrix α β ℝ) : ‖c • M‖ ≤ |c| * ‖M‖ := norm_smul_le c M

omit [Fintype γ] in
/-- Las entradas de un producto, con las filas del primero y el máximo del segundo. -/
theorem lz_porMax (M : Matrix α β ℝ) (M' : Matrix β γ ℝ) {m : ℝ} (hm : 0 ≤ m) (h : ∀ b c, |M' b c| ≤ m)
    (a : α) (c : γ) : |(M * M') a c| ≤ ‖M‖ * m := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |M a b * M' b c| ≤ ∑ b, |M a b| * m := sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h b c) (abs_nonneg _)
    _ = (∑ b, |M a b|) * m := by rw [sum_mul]
    _ ≤ ‖M‖ * m := mul_le_mul_of_nonneg_right (lz_fila M a) hm

/-- La traza de un producto, con el máximo del primero y las filas del segundo. -/
theorem lz_trazaPor (W : Matrix α β ℝ) (G : Matrix β α ℝ) {w : ℝ} (hw : 0 ≤ w) (h : ∀ a b, |W a b| ≤ w) :
    |Matrix.trace (W * G)| ≤ Fintype.card β * (w * ‖G‖) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |∑ a, G b a * W a b| ≤ ∑ _b : β, w * ‖G‖ := by
        refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a, |G b a * W a b| ≤ ∑ a, w * |G b a| := sum_le_sum fun a _ => by
              rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (h a b) (abs_nonneg _)
          _ = w * ∑ a, |G b a| := by rw [mul_sum]
          _ ≤ w * ‖G‖ := mul_le_mul_of_nonneg_left (lz_fila G b) hw
    _ = Fintype.card β * (w * ‖G‖) := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem lz_trazaMax (K : Matrix α α ℝ) {m : ℝ} (h : ∀ a, |K a a| ≤ m) :
    |Matrix.trace K| ≤ Fintype.card α * m := by
  simp only [Matrix.trace,Matrix.diag_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |K a a| ≤ ∑ _a : α, m := sum_le_sum fun a _ => h a
    _ = Fintype.card α * m := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Una cota de la acción en los vectores acotados es una cota de la norma. -/
theorem lz_accion {M : Matrix α β ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : β → ℝ, (∀ b, |v b| ≤ 1) → ∀ a, |(M.mulVec v) a| ≤ B) : ‖M‖ ≤ B := by
  refine (lz_norma hB).mpr fun a => ?_
  have k := h (fun b => if 0 ≤ M a b then 1 else -1) (fun b => by dsimp only; split_ifs <;> simp) a
  have e : (M.mulVec fun b => if 0 ≤ M a b then 1 else -1) a = ∑ b, |M a b| := by
    simp only [Matrix.mulVec,dotProduct]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [abs_of_nonneg hb,mul_one]
    · rw [abs_of_neg (lt_of_not_ge hb)]; ring
  rw [e] at k
  exact (le_abs_self _).trans k

theorem lz_unoNorma [DecidableEq α] : ‖(1 : Matrix α α ℝ)‖ ≤ 1 := by
  refine (lz_norma zero_le_one).mpr fun a => le_of_eq ?_
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; rw [Matrix.one_apply_ne (Ne.symm hb),abs_zero]
  · intro h; exact absurd (mem_univ _) h

end Norma

/-! ## 2. La clase -/

/-- Lo que le falta a M para conmutar con la lectura en las líneas madre. -/
def lz_paso (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (n : ℕ) : Matrix (LinFis (2*n)) (LinFis n) ℝ :=
  M (2*n) * md_J n (2*n) - md_J n (2*n) * M n

/-- El paso de un producto. -/
theorem lz_pasoPor (M M' : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (n : ℕ) :
    ‖lz_paso (fun n => M n * M' n) n‖ ≤ ‖M (2*n)‖ * ‖lz_paso M' n‖ + ‖lz_paso M n‖ * ‖M' n‖ := by
  have e : lz_paso (fun n => M n * M' n) n = M (2*n) * lz_paso M' n + lz_paso M n * M' n := by
    simp only [lz_paso,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (lz_porNorma _ _) (lz_porNorma _ _))

/-- Norma a lo sumo z en los lados n y 2n, y paso a lo sumo z/n. -/
structure lz_Cl (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (n : ℕ) (z : ℝ) : Prop where
  chico : ‖M n‖ ≤ z
  grande : ‖M (2*n)‖ ≤ z
  paso : ‖lz_paso M n‖ ≤ z/n

namespace lz_Cl
variable {M M' : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {n : ℕ} {z z' : ℝ}

theorem pos (h : lz_Cl M n z) : 0 ≤ z := (norm_nonneg _).trans h.chico

theorem sube (h : lz_Cl M n z) (hz : z ≤ z') : lz_Cl M n z' :=
  ⟨h.chico.trans hz,h.grande.trans hz,h.paso.trans (div_le_div_of_nonneg_right hz (Nat.cast_nonneg _))⟩

theorem uno : lz_Cl (fun _ => 1) n 1 := by
  refine ⟨lz_unoNorma,lz_unoNorma,?_⟩
  have e : lz_paso (fun _ => 1) n = 0 := by simp [lz_paso]
  rw [e,norm_zero]; positivity

theorem mas (h : lz_Cl M n z) (h' : lz_Cl M' n z') : lz_Cl (fun n => M n + M' n) n (z+z') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.chico h'.chico),
    (norm_add_le _ _).trans (add_le_add h.grande h'.grande),?_⟩
  have e : lz_paso (fun n => M n + M' n) n = lz_paso M n + lz_paso M' n := by
    simp only [lz_paso,Matrix.add_mul,Matrix.mul_add]; abel
  rw [e,add_div]
  exact (norm_add_le _ _).trans (add_le_add h.paso h'.paso)

theorem escala (h : lz_Cl M n z) (c : ℝ) : lz_Cl (fun n => c • M n) n (|c| * z) := by
  have k {α β : Type} [Fintype α] [Fintype β] {A : Matrix α β ℝ} {y : ℝ} (hA : ‖A‖ ≤ y) : ‖c • A‖ ≤ |c| * y :=
    (lz_escalaNorma c A).trans (mul_le_mul_of_nonneg_left hA (abs_nonneg c))
  refine ⟨k h.chico,k h.grande,?_⟩
  have e : lz_paso (fun n => c • M n) n = c • lz_paso M n := by
    simp only [lz_paso,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [e,mul_div_assoc]
  exact k h.paso

theorem menos (h : lz_Cl M n z) (h' : lz_Cl M' n z') : lz_Cl (fun n => M n - M' n) n (z+z') := by
  have := h.mas (h'.escala (-1))
  simpa only [neg_smul,one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] using this

theorem por (h : lz_Cl M n z) (h' : lz_Cl M' n z') : lz_Cl (fun n => M n * M' n) n (2*z*z') := by
  have hz := h.pos
  have hz' := h'.pos
  have k {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {A : Matrix α β ℝ} {B : Matrix β γ ℝ} (hA : ‖A‖ ≤ z)
      (hB : ‖B‖ ≤ z') : ‖A * B‖ ≤ 2*z*z' := by
    refine (lz_porNorma A B).trans ((mul_le_mul hA hB (norm_nonneg _) hz).trans ?_)
    nlinarith [mul_nonneg hz hz']
  refine ⟨k h.chico h'.chico,k h.grande h'.grande,?_⟩
  refine (lz_pasoPor M M' n).trans ?_
  calc ‖M (2*n)‖ * ‖lz_paso M' n‖ + ‖lz_paso M n‖ * ‖M' n‖ ≤ z * (z'/n) + z/n * z' :=
        add_le_add (mul_le_mul h.grande h'.paso (norm_nonneg _) hz)
          (mul_le_mul h.paso h'.chico (norm_nonneg _) (by positivity))
    _ = 2*z*z'/n := by ring

theorem cero : lz_Cl (fun _ => 0) n 0 := by
  refine ⟨norm_zero.le,norm_zero.le,?_⟩
  have e : lz_paso (fun _ => 0) n = 0 := by simp [lz_paso]
  rw [e,norm_zero,zero_div]

theorem suma {M : ℕ → ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {z : ℕ → ℝ} (h : ∀ s, lz_Cl (M s) n (z s)) (S : ℕ) :
    lz_Cl (fun n => ∑ s ∈ range S, M s n) n (∑ s ∈ range S, z s) := by
  induction S with
  | zero => simpa only [range_zero,sum_empty] using cero
  | succ S ih => simpa only [sum_range_succ] using ih.mas (h S)

end lz_Cl

end
end ReinasTercero
#print axioms ReinasTercero.lz_Cl.por
