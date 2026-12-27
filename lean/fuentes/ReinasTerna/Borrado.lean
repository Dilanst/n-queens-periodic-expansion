import ReinasNexos

/-! Una aproximación simultánea en las caras propias basta para las
diferencias de logaritmos. Se conserva también su error exponencial. -/
namespace ReinasTerna.Borrado
open Finset ReinasInserta ReinasNexos
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

variable {κ : Type} {B D s : ℝ} {j : ℕ} {f : Finset κ → ℝ} {T : Finset κ}

/-- El polinomio puede ser distinto para cada T. Sus coeficientes son
comunes a todas las caras R de T, incluida la cara superior. -/
def Aproxima (T : Finset κ) (f : Finset κ → ℝ) (B D s : ℝ) : Prop :=
  ∃ w : Finset κ → ℝ, ∀ R ⊆ T,
    |f R - Palabras.serie (T.powerset.erase T) id w R| ≤
    B*s*(((T.card:ℝ)*D/s)^T.card + Real.exp (-(s/D)))

theorem anula (w : Finset κ → ℝ) :
    diferenciaActiva (Palabras.serie (T.powerset.erase T) id w) T = 0 := by
  rw [Palabras.letra]
  exact sum_eq_zero fun U hU => if_neg (mem_erase.mp hU).1

theorem resto (h : Aproxima T f B D s) :
    |diferenciaActiva f T| ≤
      (2:ℝ)^T.card * (B*s*(((T.card:ℝ)*D/s)^T.card + Real.exp (-(s/D)))) := by
  obtain ⟨w,hw⟩ := h
  let g := Palabras.serie (T.powerset.erase T) id w
  have h0 : diferenciaActiva g T = 0 := anula w
  rw [← sub_zero (diferenciaActiva f T),← h0]
  unfold diferenciaActiva
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _R ∈ T.powerset, B*s*(((T.card:ℝ)*D/s)^T.card + Real.exp (-(s/D))) := by
      refine sum_le_sum fun R hR => ?_
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hw R (mem_powerset.mp hR)
    _ = _ := by simp

theorem cola (hj : 0 < j) (hs : 0 < s) (hd : 0 < D) :
    Real.exp (-(s/D)) ≤ ((j:ℝ)*D/s)^j := by
  have hn : 0 < (j:ℝ) := by exact_mod_cast hj
  have ht : 0 < s/D/j := by positivity
  have e : Real.exp (-(s/D/j)) ≤ (j:ℝ)*D/s := by
    rw [Real.exp_neg]
    have h₁ := Real.add_one_le_exp (s/D/j)
    have h₂ : s/D/j ≤ Real.exp (s/D/j) := by linarith only [h₁]
    rw [← one_div]
    exact (one_div_le_one_div_of_le ht h₂).trans_eq (by field_simp <;> ring)
  have ha : -(s/D) = (j:ℝ)*(-(s/D/j)) := by field_simp <;> ring
  rw [ha,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le e _

def radio (D : ℝ) := 2 * Real.exp 1 * D

theorem escala (hj : 0 < j) (hs : 0 < s) (hd : 0 < D) (hb : 0 ≤ B) :
    (2:ℝ)^j * (B*s*(((j:ℝ)*D/s)^j + Real.exp (-(s/D)))) ≤
      2*B*radio D * (j.factorial:ℝ) * (radio D/s)^(j-1) := by
  have hn : 0 < (j:ℝ) := by exact_mod_cast hj
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (j:ℝ) hn.le j)
  rw [show Real.exp (j:ℝ) = Real.exp 1^j by rw [← Real.exp_nat_mul,mul_one]] at hp
  calc
    _ ≤ (2:ℝ)^j * (B*s*(((j:ℝ)*D/s)^j + ((j:ℝ)*D/s)^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (cola hj hs hd)) (by positivity)) (by positivity)
    _ = (2*B*s*(2*D/s)^j) * (j:ℝ)^j := by simp only [div_pow,mul_pow];ring
    _ ≤ (2*B*s*(2*D/s)^j) * (Real.exp 1^j * j.factorial) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2*B*s * (j.factorial:ℝ) * (radio D/s)^j := by
      unfold radio
      simp only [div_pow,mul_pow]
      ring
    _ = _ := by
      have he : (radio D/s)^j = (radio D/s)^(j-1)*(radio D/s) := by
        rw [← pow_succ,Nat.sub_add_cancel hj]
      rw [he]
      field_simp
      <;> ring

theorem menor (h : Aproxima T f B D s) (ht : T.Nonempty)
    (hs : 0 < s) (hd : 0 < D) (hb : 0 ≤ B) :
    |diferenciaActiva f T| ≤
      2*B*radio D * (T.card.factorial:ℝ) * (radio D/s)^(T.card-1) :=
  (resto h).trans (escala (card_pos.mpr ht) hs hd hb)

end
end ReinasTerna.Borrado
