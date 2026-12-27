import ReinasTramo.Producto
import ReinasTramo.Salida
namespace ReinasTramo
open Finset ReinasTrayecto ReinasExistencia ReinasFila ReinasPuente
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

def carga (M i : ℕ) := 3*(Real.log ((i:ℝ)+1) - Real.log (M:ℝ))

/-- Número de órdenes compatibles antes del paso dividido por el número
después del paso. La orientación en i es la del número que queda. -/
def pago (i : ℕ) (w : ℝ) (d : ℕ → ℝ) : ℝ := w * (d (i+1) / d i) / ((i:ℝ)+1)

theorem cadena {q : ℝ} {M : ℕ} (w d : ℕ → ℝ) (hq : 0 < q)
    (hw : ∀ i < M, 0 < w i) (hd : ∀ i ≤ M, 0 < d i)
    (h0 : d 0 = 1) (hm : d M = q * (M.factorial:ℝ)) :
    (∑ i ∈ range M, Real.log (pago i (w i) d)) =
      (∑ i ∈ range M, Real.log (w i)) + Real.log q := by
  have h := sumaLog M 0
  simp at h
  have hf : 0 < (M.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp : ∀ i ∈ range M, Real.log (pago i (w i) d) =
      Real.log (w i) + (Real.log (d (i+1)) - Real.log (d i)) - Real.log ((i:ℝ)+1) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hx := hw i hi'
    have hy := hd i hi'.le
    have hz := hd (i+1) hi'
    unfold pago
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx.ne' (by positivity),
      Real.log_div hz.ne' hy.ne']
  rw [sum_congr rfl hp, sum_sub_distrib,sum_add_distrib,
    sum_range_sub (fun i => Real.log (d i)), h,h0,hm,Real.log_mul hq.ne' hf.ne',Real.log_one]
  ring

theorem mediaLog {α : Type} (T : Finset α) (v : α → ℝ) {a : ℝ}
    (ha : 0 < a) (hv : ∀ x ∈ T, 0 < v x)
    (hs : ∑ x ∈ T, v x ≤ T.card * a) :
    (∑ x ∈ T, Real.log (v x)) ≤ T.card * Real.log a := by
  have h : ∀ x ∈ T, Real.log (v x) - Real.log a ≤ v x / a - 1 := by
    intro x hx
    rw [← Real.log_div (hv x hx).ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hv x hx) ha)
  have hh := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at hh
  linarith only [hh, (div_le_iff₀ ha).mpr hs]

/-- El producto de los pesos sin inclinar es el mismo en cada terminación.
Solo la frecuencia de las vacantes depende de la posición revelada. -/
theorem revela {α : Type} {q A C : ℝ} {M s : ℕ} (T : Finset α)
    (w d : α → ℕ → ℝ) (vac : α → ℕ → ℝ)
    (hT : T.Nonempty) (hq : 0 < q) (hM : 0 < M) (hC : 0 ≤ C)
    (hw : ∀ x ∈ T, ∀ i < M, 0 < w x i)
    (hd : ∀ x ∈ T, ∀ i ≤ M, 0 < d x i)
    (h0 : ∀ x ∈ T, d x 0 = 1) (hm : ∀ x ∈ T, d x M = q * (M.factorial:ℝ))
    (peso : ∀ x ∈ T, (∑ i ∈ range M, Real.log (w x i)) =
      -A - 3*(s:ℝ) + ∑ i ∈ range M, vac x i * carga M i)
    (freq : ∀ i < M, (∑ x ∈ T, vac x i) = T.card * (((M:ℝ)-s)/M))
    (masa : ∀ i < M, (∑ x ∈ T, pago i (w x i) (d x)) ≤
      T.card * ((((i:ℝ)+1)/M)^3+C/M)) :
    Real.log q - A - 3*(s:ℝ) ≤ ∑ i ∈ range M, (Real.log ((((i:ℝ)+1)/M)^3+C/M) -
        (((M:ℝ)-s)/M)*carga M i) := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hT' : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  let F (x : α) (i : ℕ) := Real.log (pago i (w x i) (d x)) - vac x i * carga M i
  have hF : ∀ x ∈ T, (∑ i ∈ range M, F x i) = Real.log q - A - 3*(s:ℝ) := by
    intro x hx
    unfold F
    rw [sum_sub_distrib, cadena (w x) (d x) hq (hw x hx) (hd x hx) (h0 x hx) (hm x hx), peso x hx]
    ring
  apply le_of_mul_le_mul_left _ hT'
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl hF, sum_comm, mul_sum]
  apply sum_le_sum
  intro i hi
  have hl := mem_range.mp hi
  have hpos (x) (hx : x ∈ T) : 0 < pago i (w x i) (d x) := by
    exact div_pos (mul_pos (hw x hx i hl) (div_pos (hd x hx _ hl) (hd x hx i hl.le))) (by positivity)
  have hlog := mediaLog T _ (by positivity) hpos (masa i hl)
  unfold F
  rw [sum_sub_distrib, ← sum_mul, freq i hl, mul_sub, ← mul_assoc]
  exact sub_le_sub hlog le_rfl

end
end ReinasTramo
