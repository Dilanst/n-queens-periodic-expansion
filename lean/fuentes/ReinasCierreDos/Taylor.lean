import ReinasUnion.Actividad

/-! Contracción después del centrado. El parámetro d es el del peso
de las caras. El grado de Taylor p se elige independientemente de d. -/
namespace ReinasCierreDos.Taylor
open Finset ReinasUnion.Norma
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {κ ι : Type} {s : ℕ} (A : Finset κ) (r : κ → Fin s) (d : ℕ)

theorem suma (I : Finset ι) (v : ι → Finset κ → ℝ) :
    precio A r d (fun Y => ∑ i ∈ I, v i Y) ≤ ∑ i ∈ I, precio A r d (v i) := by
  induction I using Finset.induction_on with
  | empty => simp [precio,ReinasInserta.diferenciaActiva]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    have h := triangular A r d (v i) (fun Y => ∑ j ∈ I, v j Y) 1
    simp only [abs_one,one_mul] at h
    exact h.trans (add_le_add le_rfl ih)

/-- Cada índice puede ser una palabra de direcciones. El coeficiente
se toma en norma uniforme y el momento en la suma de normas. -/
theorem pareja (I : Finset ι) (a M : ι → Finset κ → ℝ)
    {x : ℝ} (ha : ∀ i ∈ I, precio A r d (a i) ≤ x) :
    precio A r d (fun Y => ∑ i ∈ I, a i Y * M i Y) ≤ x * ∑ i ∈ I, precio A r d (M i) := by
  refine (suma A r d I (fun i Y => a i Y * M i Y)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => (producto A r d (a i) (M i)).trans
    (mul_le_mul_of_nonneg_right (ha i hi) (pago _ _ _ _))

/-- B paga el exponente de los momentos, C el de la corrección del
menor. Son cotas en el cubo, antes de evaluar una máscara. -/
def tasa (B C m : ℝ) : ℝ := Real.exp (C+1)^2 * (B+1) / m

def radio (l : ℕ) (B : ℝ) := Real.sqrt ((l:ℝ)/(B+l))
def razon (l : ℕ) (B C m : ℝ) := Real.exp (C+1) * Real.sqrt ((B+l)/m)

variable {l p : ℕ} {m B C x y : ℝ}

theorem escala (hl : 0 < l) (hB : 0 ≤ B) :
    0 < radio l B ∧ radio l B ≤ 1 ∧ B * radio l B ^ 2 ≤ l := by
  have h : 0 < B + l := by positivity
  unfold radio
  refine ⟨by positivity,Real.sqrt_le_one.mpr ((div_le_one h).mpr (by linarith)),?_⟩
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ h]
  nlinarith [sq_nonneg (l:ℝ)]

theorem radios (hl : 0 < l) (hm : 0 < m) (hB : 0 ≤ B) :
    Real.sqrt (m*l) * radio l B * razon l B C m = l * Real.exp (C+1) := by
  unfold radio razon
  have hh : B + (l:ℝ) ≠ 0 := by positivity
  rw [mul_left_comm _ (Real.exp _),← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity),
    show m*(l:ℝ)*(l/(B+l))*((B+l)/m) = (l:ℝ)^2 by field_simp;ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem combina (hl : 0 < l) (hm : 0 < m) (hB : 0 ≤ B)
    (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x * Real.sqrt (m*l) ^ l ≤ Real.exp (C*l))
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 →
       y ≤ (l.factorial:ℝ) * t⁻¹ ^ l * Real.exp (B*t^2)) :
    x * y ≤ razon l B C m ^ l := by
  obtain ⟨ht,ht',ht₂⟩ := escala hl hB
  have hf : (l.factorial:ℝ) ≤ (l:ℝ)^l := by exact_mod_cast Nat.factorial_le_pow l
  have he : y * (radio l B)^l ≤ (l:ℝ)^l * Real.exp l := by
    refine (mul_le_mul_of_nonneg_right (hb _ ht ht') (by positivity : 0 ≤ radio l B ^ l)).trans ?_
    rw [mul_right_comm _ (Real.exp _),mul_assoc (l.factorial:ℝ),← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,mul_one]
    exact mul_le_mul hf (Real.exp_le_exp.mpr ht₂) (Real.exp_pos _).le (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.sqrt (m*l) * radio l B)^l)
  rw [← mul_pow,radios hl hm hB]
  calc
    _ = (x * Real.sqrt (m*l) ^ l) * (y * (radio l B)^l) := by rw [mul_pow];ring
    _ ≤ Real.exp (C*l) * ((l:ℝ)^l * Real.exp l) :=
      mul_le_mul ha he (mul_nonneg hy (pow_nonneg ht.le _)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm,← Real.exp_add,mul_pow,← Real.exp_nat_mul]
      ring_nf

theorem cuadrado (hm : 0 < m) (hB : 0 ≤ B) :
    razon l B C m ^ 2 = Real.exp (C+1)^2 * (B+l)/m := by
  rw [razon,mul_pow,Real.sq_sqrt (by positivity),mul_div_assoc]

/-- Se conservan dos factores de la razón antes de sumar. -/
theorem grado (hl : 2 ≤ l) (hlp : l ≤ p) (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m) :
    razon l B C m ^ l ≤ tasa B C m * l * (1/2:ℝ)^(l-2) := by
  have hle : (l:ℝ) ≤ p := by exact_mod_cast hlp
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have h2 : razon l B C m ^ 2 ≤ (1/2:ℝ)^2 := by
    rw [cuadrado hm hB,div_le_iff₀ hm]
    linarith only [hp,mul_le_mul_of_nonneg_left hle (sq_nonneg (Real.exp (C+1)))]
  have h3 : razon l B C m ≤ (1/2:ℝ) := by nlinarith only [h2]
  have h4 : razon l B C m ^ 2 ≤ tasa B C m * l := by
    rw [cuadrado hm hB,tasa,div_mul_eq_mul_div, mul_assoc (Real.exp (C+1)^2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left h1 hB])
        (sq_nonneg _)) hm.le
  conv => lhs; arg 2; rw [show l = 2+(l-2) by omega]
  rw [pow_add]
  exact mul_le_mul h4 (pow_le_pow_left₀ (by unfold razon;positivity) h3 _)
    (by unfold razon;positivity) (by unfold tasa;positivity)

theorem serie (p : ℕ) : (∑ l ∈ Icc 2 p, (l:ℝ)*(1/2:ℝ)^(l-2)) ≤ 6 := by
  have h (k : ℕ) : (∑ l ∈ Icc 2 (k+1), (l:ℝ)*(1/2:ℝ)^(l-2)) +
      2*((k:ℝ)+3)*(1/2:ℝ)^k = 6 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [← Nat.Icc_insert_succ_right (by omega : 2 ≤ (k+1)+1),sum_insert (by simp),
        show k+1+1-2 = k by omega,pow_succ]
      push_cast
      linarith only [ih]
  cases p with
  | zero => norm_num
  | succ k => exact (le_add_of_nonneg_right (by positivity)).trans_eq (h k)

theorem total {τ : Type} [Fintype τ] (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (a M : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ)
    (x : ℕ → ℝ)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧
      x l * Real.sqrt (m*l) ^ l ≤ Real.exp (C*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l)
    (hb : ∀ l ∈ Icc 2 p, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∑ i, precio A r d (M l i)) ≤ (l.factorial:ℝ) * t⁻¹ ^ l * Real.exp (B*t^2)) :
    precio A r d (fun Y => ∑ l ∈ Icc 2 p, ∑ i, a l i Y * M l i Y) ≤ 6*tasa B C m := by
  have h0 : 0 ≤ tasa B C m := by unfold tasa; positivity
  refine (suma A r d _ (fun l Y => ∑ i, a l i Y * M l i Y)).trans ?_
  calc
    _ ≤ ∑ l ∈ Icc 2 p, tasa B C m * ((l:ℝ)*(1/2:ℝ)^(l-2)) := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
      obtain ⟨hpos,hx,hy⟩ := ha l hl
      have ht := combina (by omega : 0 < l) hm hB hpos
        (sum_nonneg (s:=univ) (fun i _ => pago A r d (M l i))) hx (hb l hl)
      rw [← mul_assoc]
      exact (pareja A r d univ (a l) (M l) (fun i _ => hy i)).trans
        (ht.trans (grado hl₁ hl₂ hm hB hp))
    _ ≤ _ := by rw [← mul_sum,mul_comm (6:ℝ)];exact mul_le_mul_of_nonneg_left (serie p) h0

end
end ReinasCierreDos.Taylor
