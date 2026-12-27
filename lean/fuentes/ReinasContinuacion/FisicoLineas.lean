import ReinasContinuacion.FisicoMeta
import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.FisicoEnsamblaje
import ReinasContinuacion.Congeladas
import ReinasFila.Atomos
import ReinasDiscrepancia.Cierre

/-!
# A5e′: deriva física de las líneas vivas

Prueba de `LeyLineasDesdeVacancias`, enunciada en `FisicoMeta`: la reconstrucción física (B3) y la
estabilidad de las vacancias (P4) dan `LeyDerivaLineasFisica`.

* Identidad exacta (`fdl_identidad`). La suma sobre las filas libres de la deriva de la coordenada
  firmada de una línea viva j es, intervalo a intervalo, menos las casillas de j que matan las
  jugadas que no la congelan (una casilla muere por sus otras tres líneas: cada una pesa 1 menos su
  vacancia y menos la propia casilla) y menos (n − t − 1 + h_j) pasos de la referencia.
* Vacancias (`fdl_errorVac`). Se sustituyen las de Bethe por u/U(x); cada oblicua corta la línea a
  lo sumo una vez, de modo que el error total es n · `errorVacancias`.
* Un intervalo (`fdl_tramo`). Casillas vivas contra la referencia integral: oscilación Lipschitz de
  las vacancias del perfil, discrepancia del intervalo y resto de Taylor del paso, con
  x ∂ₓ(x U_a U_b) = x U_a U_b (3 − a/U_a − b/U_b).
* Tipos de línea (`fdl_axial`, `fdl_oblicua`) y orden de las constantes (`lineasDesdeVacancias`):
  A = (3 + A_P4)/b, ε_P4 = bε/3, la partición fina absorbe la oscilación y n grande el resto.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Álgebra puntual de la referencia -/

/-- U = u + x(1 − u). -/
def fdl_U (u x : ℝ) : ℝ := u + x * (1 - u)

/-- Integrando de la referencia: x U_a U_b. -/
def fdl_P (a b x : ℝ) : ℝ := x * fdl_U a x * fdl_U b x

/-- x ∂ₓP, escrito sin divisiones. -/
def fdl_Q (a b x : ℝ) : ℝ := 3 * x * fdl_U a x * fdl_U b x - x * a * fdl_U b x - x * fdl_U a x * b

/-- Vacancia prevista u/U(x). -/
def fdl_f (u x : ℝ) : ℝ := u / fdl_U u x

/-- Tasa de muerte prevista de una casilla viva: 3 − a/U_a − b/U_b. -/
def fdl_psi (a b x : ℝ) : ℝ := 3 - fdl_f a x - fdl_f b x

theorem fdl_Uge {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx1 : x ≤ 1) :
    x ≤ fdl_U u x ∧ fdl_U u x ≤ 1 := by
  unfold fdl_U; constructor <;> nlinarith

theorem fdl_Upos {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < fdl_U u x := lt_of_lt_of_le hx0 (fdl_Uge hu0 hu1 hx1).1

theorem fdl_fRango {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ fdl_f u x ∧ fdl_f u x ≤ 1 := by
  have hU := fdl_Upos hu0 hu1 hx0 hx1
  unfold fdl_f
  refine ⟨div_nonneg hu0 hU.le, (div_le_one hU).mpr ?_⟩
  unfold fdl_U; nlinarith

theorem fdl_fLip {u v x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) : |fdl_f u x - fdl_f v x| ≤ |u - v| / x := by
  have hu := fdl_Uge hu0 hu1 hx1
  have hv := fdl_Uge hv0 hv1 hx1
  have hUu := fdl_Upos hu0 hu1 hx0 hx1
  have hUv := fdl_Upos hv0 hv1 hx0 hx1
  have he : fdl_f u x - fdl_f v x = x * (u - v) / (fdl_U u x * fdl_U v x) := by
    unfold fdl_f; field_simp; unfold fdl_U; ring
  rw [he, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos (mul_pos hUu hUv),
    div_le_div_iff₀ (mul_pos hUu hUv) hx0]
  have : x * x ≤ fdl_U u x * fdl_U v x := mul_le_mul hu.1 hv.1 hx0.le hUu.le
  nlinarith [abs_nonneg (u - v)]

theorem fdl_psiRango {a b x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) : |fdl_psi a b x| ≤ 3 := by
  have h1 := fdl_fRango ha0 ha1 hx0 hx1
  have h2 := fdl_fRango hb0 hb1 hx0 hx1
  unfold fdl_psi
  rw [abs_le]; constructor <;> linarith

theorem fdl_psiLip {a b a' b' x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ha0' : 0 ≤ a') (ha1' : a' ≤ 1) (hb0' : 0 ≤ b') (hb1' : b' ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1)
    {lam : ℝ} (hla : |a - a'| ≤ lam) (hlb : |b - b'| ≤ lam) :
    |fdl_psi a b x - fdl_psi a' b' x| ≤ 2 * lam / x := by
  have h1 := fdl_fLip ha0 ha1 ha0' ha1' hx0 hx1
  have h2 := fdl_fLip hb0 hb1 hb0' hb1' hx0 hx1
  have he : fdl_psi a b x - fdl_psi a' b' x = -(fdl_f a x - fdl_f a' x) - (fdl_f b x - fdl_f b' x) := by
    unfold fdl_psi; ring
  rw [he]
  calc _ ≤ |fdl_f a x - fdl_f a' x| + |fdl_f b x - fdl_f b' x| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
    _ ≤ |a - a'| / x + |b - b'| / x := add_le_add h1 h2
    _ ≤ lam / x + lam / x := add_le_add (div_le_div_of_nonneg_right hla hx0.le)
        (div_le_div_of_nonneg_right hlb hx0.le)
    _ = 2 * lam / x := by ring

theorem fdl_Pnn {a b x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ fdl_P a b x := by
  unfold fdl_P
  have h1 := fdl_Uge ha0 ha1 hx1
  have h2 := fdl_Uge hb0 hb1 hx1
  exact mul_nonneg (mul_nonneg hx0 (hx0.trans h1.1)) (hx0.trans h2.1)

theorem fdl_QP {a b x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) : fdl_Q a b x = fdl_P a b x * fdl_psi a b x := by
  have hUa := fdl_Upos ha0 ha1 hx0 hx1
  have hUb := fdl_Upos hb0 hb1 hx0 hx1
  unfold fdl_Q fdl_P fdl_psi fdl_f
  field_simp
  ring

/-- Resto de Taylor de un paso: el polinomio es cúbico en x. -/
theorem fdl_taylor {a b x : ℝ} {n : ℕ} (hn : 0 < n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(n:ℝ) * x * (fdl_P a b (x - 1/n) - fdl_P a b x) + fdl_Q a b x| ≤ 5 / n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have he : (n:ℝ) * x * (fdl_P a b (x - 1/n) - fdl_P a b x) + fdl_Q a b x =
      x * ((2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x) / (2*n) - (1-a)*(1-b) / n^2) := by
    unfold fdl_P fdl_Q fdl_U; field_simp; ring
  rw [he]
  have hA0 : 0 ≤ a*(1-b) + (1-a)*b := by nlinarith
  have hA1 : a*(1-b) + (1-a)*b ≤ 1 := by nlinarith
  have hB0 : 0 ≤ (1-a)*(1-b) := by nlinarith
  have hB1 : (1-a)*(1-b) ≤ 1 := by nlinarith
  have hu0 : 0 ≤ (2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x) / (2*n) := by positivity
  have hu1 : (2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x) / (2*n) ≤ 4 / n := by
    have h8 : 2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x ≤ 8 := by
      nlinarith [mul_le_mul hB1 hx1 hx0 zero_le_one]
    rw [div_le_div_iff₀ (by positivity) hnp]
    nlinarith
  have hv0 : 0 ≤ (1-a)*(1-b) / n^2 := by positivity
  have hv1 : (1-a)*(1-b) / n^2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hnp]
    nlinarith
  rw [abs_le]
  constructor
  · have : x * ((1-a)*(1-b) / n^2) ≤ 1 / n := by nlinarith
    have h5 : 0 ≤ x * ((2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x) / (2*n)) := by positivity
    have h6 : (1:ℝ) / n ≤ 5 / n := by
      rw [div_le_div_iff_of_pos_right hnp]; norm_num
    nlinarith
  · have h7 : x * ((2*(a*(1-b) + (1-a)*b) + 6*((1-a)*(1-b))*x) / (2*n)) ≤ 4 / n := by nlinarith
    have h8 : 0 ≤ x * ((1-a)*(1-b) / n^2) := by positivity
    have h9 : (4:ℝ) / n ≤ 5 / n := by
      rw [div_le_div_iff_of_pos_right hnp]; norm_num
    nlinarith

/-! ## Un intervalo de la partición -/

theorem fdl_contP {a b : ℝ → ℝ} (hca : Continuous a) (hcb : Continuous b) (x : ℝ) :
    Continuous (fun y => fdl_P (a y) (b y) x) := by
  unfold fdl_P fdl_U; fun_prop

/-- Deriva de un intervalo: casillas vivas contra la referencia integral, con la oscilación de las
vacancias (λ), la discrepancia del intervalo y el resto de Taylor. -/
theorem fdl_tramo {n : ℕ} (hn : 0 < n) {x lam : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {a b : ℝ → ℝ} (ha : ∀ y, 0 ≤ a y ∧ a y ≤ 1) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ 1)
    (hca : Continuous a) (hcb : Continuous b) {α β : ℝ} (hαβ : α ≤ β)
    (hlip : ∀ y ∈ Set.Icc α β, |a y - a α| ≤ lam ∧ |b y - b α| ≤ lam)
    {ι : Type} (T : Finset ι) (pos : ι → ℝ) (hT : ∀ i ∈ T, pos i ∈ Set.Icc α β) :
    |∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x +
        (n:ℝ) * x * ((n:ℝ) * ((∫ y in α..β, fdl_P (a y) (b y) (x - 1/n)) -
          ∫ y in α..β, fdl_P (a y) (b y) x))| ≤
      (2*lam/x) * (T.card + n * ∫ y in α..β, fdl_P (a y) (b y) x) +
        3 * |(T.card:ℝ) - n * ∫ y in α..β, fdl_P (a y) (b y) x| + 5 * (β - α) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hlam : 0 ≤ lam := by
    have := (hlip α ⟨le_rfl, hαβ⟩).1
    rwa [sub_self, abs_zero] at this
  set I₁ := ∫ y in α..β, fdl_P (a y) (b y) x with hI₁
  set I₀ := ∫ y in α..β, fdl_P (a y) (b y) (x - 1/n) with hI₀
  set ψ₀ := fdl_psi (a α) (b α) x with hψ₀
  have hψ : ∀ y ∈ Set.Icc α β, |fdl_psi (a y) (b y) x - ψ₀| ≤ 2 * lam / x := fun y hy =>
    fdl_psiLip (ha y).1 (ha y).2 (hb y).1 (hb y).2 (ha α).1 (ha α).2 (hb α).1 (hb α).2 hx0 hx1
      (hlip y hy).1 (hlip y hy).2
  have h1 : |∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x - T.card * ψ₀| ≤
      T.card * (2 * lam / x) := by
    have e : ∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x - T.card * ψ₀ =
        ∑ i ∈ T, (fdl_psi (a (pos i)) (b (pos i)) x - ψ₀) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ T, 2 * lam / x := sum_le_sum fun i hi => hψ _ (hT i hi)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc₁ := fdl_contP hca hcb x
  have hc₀ := fdl_contP hca hcb (x - 1/n)
  have hlin : ψ₀ * I₁ + (n:ℝ) * x * (I₀ - I₁) =
      ∫ y in α..β, (ψ₀ * fdl_P (a y) (b y) x +
        (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x)) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
    · exact hc₀.intervalIntegrable _ _
    · exact hc₁.intervalIntegrable _ _
    · exact (continuous_const.mul hc₁).intervalIntegrable _ _
    · exact (continuous_const.mul (hc₀.sub hc₁)).intervalIntegrable _ _
  have hg : Continuous (fun y => 5 / (n:ℝ) + 2 * lam / x * fdl_P (a y) (b y) x) :=
    continuous_const.add (continuous_const.mul hc₁)
  have h2 : |∫ y in α..β, (ψ₀ * fdl_P (a y) (b y) x +
        (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x))| ≤
      ∫ y in α..β, (5 / (n:ℝ) + 2 * lam / x * fdl_P (a y) (b y) x) := by
    have hb' := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun y => ψ₀ * fdl_P (a y) (b y) x +
        (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x))
      (g := fun y => 5 / (n:ℝ) + 2 * lam / x * fdl_P (a y) (b y) x) ?_ (hg.intervalIntegrable α β)
    · rw [Real.norm_eq_abs] at hb'
      refine hb'.trans (le_of_eq (abs_of_nonneg ?_))
      refine intervalIntegral.integral_nonneg hαβ fun y _ => ?_
      have := fdl_Pnn (ha y).1 (ha y).2 (hb y).1 (hb y).2 hx0.le hx1
      positivity
    · rw [Set.uIoc_of_le hαβ]
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (MeasureTheory.ae_of_all _ fun y hy => ?_)
      have hy' : y ∈ Set.Icc α β := Set.Ioc_subset_Icc_self hy
      rw [Real.norm_eq_abs]
      have hQ := fdl_QP (ha y).1 (ha y).2 (hb y).1 (hb y).2 hx0 hx1
      have hTy := fdl_taylor hn (ha y).1 (ha y).2 (hb y).1 (hb y).2 hx0.le hx1
      have hP := fdl_Pnn (ha y).1 (ha y).2 (hb y).1 (hb y).2 hx0.le hx1
      have e : ψ₀ * fdl_P (a y) (b y) x +
          (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x) =
          ((n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x) + fdl_Q (a y) (b y) x) +
            fdl_P (a y) (b y) x * (ψ₀ - fdl_psi (a y) (b y) x) := by
        rw [hQ]; ring
      show |ψ₀ * fdl_P (a y) (b y) x +
          (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x)| ≤
        5 / (n:ℝ) + 2 * lam / x * fdl_P (a y) (b y) x
      rw [e]
      refine (abs_add _ _).trans (add_le_add hTy ?_)
      rw [abs_mul, abs_of_nonneg hP, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ y hy') hP
  have hint : ∫ y in α..β, (5 / (n:ℝ) + 2 * lam / x * fdl_P (a y) (b y) x) =
      5 / n * (β - α) + 2 * lam / x * I₁ := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    · ring
    · exact continuous_const.intervalIntegrable _ _
    · exact (continuous_const.mul hc₁).intervalIntegrable _ _
  have e3 : ∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x + (n:ℝ) * x * ((n:ℝ) * (I₀ - I₁)) =
      (∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x - T.card * ψ₀) +
        ψ₀ * ((T.card:ℝ) - n * I₁) + n * (ψ₀ * I₁ + (n:ℝ) * x * (I₀ - I₁)) := by ring
  rw [e3, hlin]
  have hψ3 : |ψ₀| ≤ 3 := fdl_psiRango (ha α).1 (ha α).2 (hb α).1 (hb α).2 hx0 hx1
  calc _ ≤ |∑ i ∈ T, fdl_psi (a (pos i)) (b (pos i)) x - T.card * ψ₀| +
        |ψ₀ * ((T.card:ℝ) - n * I₁)| + |(n:ℝ) * ∫ y in α..β, (ψ₀ * fdl_P (a y) (b y) x +
          (n:ℝ) * x * (fdl_P (a y) (b y) (x - 1/n) - fdl_P (a y) (b y) x))| := abs_add_three _ _ _
    _ ≤ T.card * (2 * lam / x) + 3 * |(T.card:ℝ) - n * I₁| +
        n * (5 / n * (β - α) + 2 * lam / x * I₁) := by
      refine add_le_add (add_le_add h1 ?_) ?_
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hψ3 (abs_nonneg _)
      · rw [abs_mul, abs_of_pos hnp, ← hint]
        exact mul_le_mul_of_nonneg_left h2 hnp.le
    _ = _ := by field_simp; ring

/-! ## Identidad exacta de la deriva de una línea viva -/

/-- Vacancia de Bethe de la línea l: masa de su átomo unario si es oblicua. -/
def fdl_h (n : ℕ) (q : Peso) (l : ℕ) : ℝ := if 2*n ≤ l then q {l} else 0

/-- Casillas vivas de una máscara: átomos de cuatro líneas. -/
def fdl_cas (n : ℕ) (L : Finset ℕ) : Finset (Finset ℕ) := (atomos n L).filter (fun S => S.card = 4)

theorem fdl_celda {n : ℕ} {L S : Finset ℕ} (hS : S ∈ fdl_cas n L) : ∃ i c : Fin n, S = cuatro i c := by
  obtain ⟨ha, h4⟩ := mem_filter.mp hS
  rcases (memAtomo.mp ha).2 with h | ⟨l, _, _, rfl⟩
  · exact h
  · simp at h4

theorem fdl_tramoCas {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ} {S : Finset ℕ}
    (hS : S ∈ tramoD π t z j) : S ∈ fdl_cas n (vivas π t z) ∧ j ∈ S := by
  unfold tramoD at hS
  have h := mem_filter.mp hS
  exact ⟨mem_filter.mpr ⟨h.1, h.2.1⟩, h.2.2⟩

/-- Suma sobre las jugadas legales = suma sobre las casillas vivas. -/
theorem fdl_sumaCasillas {n t : ℕ} (π : OrdenFila n) (z : Posicion n) (g : Finset ℕ → ℝ) :
    ∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, g (cuatro r k) =
      ∑ S ∈ fdl_cas n (vivas π t z), g S := by
  rw [sum_sigma']
  refine sum_bij (fun x _ => cuatro x.1 x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_sigma] at hx
    exact mem_filter.mpr ⟨(atomoCelda _ _).mpr hx, cardCuatro _ _⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := cuatroIgual h
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro S hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS
    exact ⟨⟨i, c⟩, mem_sigma.mpr ((atomoCelda _ _).mp (mem_filter.mp hS).1), rfl⟩
  · intro x _; rfl

theorem fdl_masaTotal {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ}
    (hp : Perfil π t z q C c γ) (ht : t ≤ n) :
    ∑ S ∈ fdl_cas n (vivas π t z), q S = ((n-t:ℕ):ℝ) := by
  rw [← fdl_sumaCasillas]
  have h := margenFila hp (fun _ => (1:ℝ))
  simp only [mul_one] at h
  rw [h, sum_const, card_compl, Fintype.card_fin, tarjetaRuta π ht, nsmul_eq_mul, mul_one]

theorem fdl_seis {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {l : ℕ} (hl : l ∈ vivas π t z) :
    l < 6*n := by
  unfold vivas libres at hl
  simp only [mem_sdiff, mem_range] at hl
  exact hl.1.1

/-- Masa de las casillas vivas de una línea viva: 1 menos su vacancia. -/
theorem fdl_masaLinea {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ}
    (hp : Perfil π t z q C c γ) {l : ℕ} (hl : l ∈ vivas π t z) :
    ∑ S ∈ (fdl_cas n (vivas π t z)).filter (fun S => l ∈ S), q S = 1 - fdl_h n q l := by
  have hsplit := sum_filter_add_sum_filter_not ((atomos n (vivas π t z)).filter (fun S => l ∈ S))
    (fun S => S.card = 4) q
  rw [hp.eq l hl] at hsplit
  have e1 : (fdl_cas n (vivas π t z)).filter (fun S => l ∈ S) =
      ((atomos n (vivas π t z)).filter (fun S => l ∈ S)).filter (fun S => S.card = 4) := by
    ext S
    simp only [fdl_cas, mem_filter]
    tauto
  have e2 : ∑ S ∈ ((atomos n (vivas π t z)).filter (fun S => l ∈ S)).filter
      (fun S => ¬ S.card = 4), q S = fdl_h n q l := by
    unfold fdl_h
    split_ifs with h2
    · have e : ((atomos n (vivas π t z)).filter (fun S => l ∈ S)).filter
          (fun S => ¬ S.card = 4) = {{l}} := by
        ext S
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨ha, hlS⟩, h4⟩
          rcases (memAtomo.mp ha).2 with ⟨i, c, rfl⟩ | ⟨k, _, _, rfl⟩
          · exact absurd (cardCuatro i c) h4
          · rw [mem_singleton] at hlS
            rw [hlS]
        · rintro rfl
          exact ⟨⟨memAtomo.mpr ⟨singleton_subset_iff.mpr hl, .inr ⟨l, h2, fdl_seis hl, rfl⟩⟩,
            mem_singleton_self _⟩, by simp⟩
      rw [e, sum_singleton]
    · refine sum_eq_zero fun S hS => ?_
      exfalso
      simp only [mem_filter] at hS
      obtain ⟨⟨ha, hlS⟩, h4⟩ := hS
      rcases (memAtomo.mp ha).2 with ⟨i, c, rfl⟩ | ⟨k, hk, _, rfl⟩
      · exact h4 (cardCuatro i c)
      · rw [mem_singleton] at hlS
        subst hlS
        exact h2 hk
  rw [e1]
  linarith

/-- Indicador de una casilla S de la línea j que pierde la jugada S' sin congelar j. -/
theorem fdl_indicador {n : ℕ} {S S' : Finset ℕ} {j : ℕ} (hS : ∃ i c : Fin n, S = cuatro i c)
    (hS' : ∃ i c : Fin n, S' = cuatro i c) (hj : j ∈ S) :
    (if j ∈ S' then (0:ℝ) else if Disjoint S S' then 0 else 1) =
      ∑ l ∈ S.erase j, (if l ∈ S' then (1:ℝ) else 0) - 3 * (if S' = S then 1 else 0) := by
  obtain ⟨i, c, rfl⟩ := hS
  obtain ⟨i', c', rfl⟩ := hS'
  rw [sum_boole]
  by_cases he : cuatro i' c' = cuatro i c
  · rw [he, if_pos hj, if_pos rfl]
    have ef : ((cuatro i c).erase j).filter (fun l => l ∈ cuatro i c) = (cuatro i c).erase j :=
      filter_true_of_mem (fun l hl => mem_of_mem_erase hl)
    rw [ef, card_erase_of_mem hj, cardCuatro]
    norm_num
  · rw [if_neg he]
    have hne : (i, c) ≠ (i', c') := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact he (by rw [h1, h2])
    have h1 := encuentro i c i' c' hne
    have ef : ((cuatro i c).erase j).filter (fun l => l ∈ cuatro i' c') =
        (cuatro i c ∩ cuatro i' c').erase j := by
      ext l
      simp only [mem_filter, mem_erase, mem_inter]
      tauto
    rw [ef]
    by_cases hj' : j ∈ cuatro i' c'
    · rw [if_pos hj']
      have hjm : j ∈ cuatro i c ∩ cuatro i' c' := mem_inter.mpr ⟨hj, hj'⟩
      rw [card_erase_of_mem hjm]
      have h2 : 1 ≤ (cuatro i c ∩ cuatro i' c').card := card_pos.mpr ⟨j, hjm⟩
      have h3 : (cuatro i c ∩ cuatro i' c').card - 1 = 0 := by omega
      rw [h3]
      simp
    · rw [if_neg hj']
      have hnot : j ∉ cuatro i c ∩ cuatro i' c' := fun h => hj' (mem_inter.mp h).2
      rw [erase_eq_of_not_mem hnot]
      by_cases hd : Disjoint (cuatro i c) (cuatro i' c')
      · rw [if_pos hd, disjoint_iff_inter_eq_empty.mp hd]
        simp
      · rw [if_neg hd]
        have h3 : (cuatro i c ∩ cuatro i' c').card = 1 := by
          have hpos : 0 < (cuatro i c ∩ cuatro i' c').card :=
            card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
          omega
        rw [h3]
        simp

/-- Masa de las jugadas que matan la casilla S sin congelar j. -/
theorem fdl_perdidas {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ}
    (hp : Perfil π t z q C c γ) {j : ℕ} {S : Finset ℕ} (hS : S ∈ fdl_cas n (vivas π t z))
    (hj : j ∈ S) :
    ∑ S' ∈ fdl_cas n (vivas π t z), q S' * (if j ∈ S' then (0:ℝ) else if Disjoint S S' then 0 else 1) =
      ∑ l ∈ S.erase j, (1 - fdl_h n q l) - 3 * q S := by
  have e0 : ∀ S' ∈ fdl_cas n (vivas π t z),
      q S' * (if j ∈ S' then (0:ℝ) else if Disjoint S S' then 0 else 1) =
        q S' * (∑ l ∈ S.erase j, (if l ∈ S' then (1:ℝ) else 0) - 3 * (if S' = S then 1 else 0)) :=
    fun S' hS' => by rw [fdl_indicador (fdl_celda hS) (fdl_celda hS') hj]
  rw [sum_congr rfl e0]
  conv_lhs => simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]
  have hSL : S ⊆ vivas π t z := (memAtomo.mp (mem_filter.mp hS).1).1
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    rw [← fdl_masaLinea hp (hSL (mem_of_mem_erase hl)), sum_filter]
    refine sum_congr rfl fun S' _ => ?_
    split_ifs <;> simp
  · have e : ∀ S' ∈ fdl_cas n (vivas π t z), q S' * (3 * (if S' = S then (1:ℝ) else 0)) =
        if S' = S then 3 * q S else 0 := by
      intro S' _
      split_ifs with h
      · rw [h]; ring
      · ring
    rw [sum_congr rfl e, sum_ite_eq', if_pos hS]

/-- Masa de las jugadas que no congelan la línea viva j. -/
theorem fdl_masaFuera {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ}
    (hp : Perfil π t z q C c γ) (ht : t ≤ n) {j : ℕ} (hj : j ∈ vivas π t z) :
    ∑ S' ∈ fdl_cas n (vivas π t z), q S' * (if j ∈ S' then (0:ℝ) else 1) =
      ((n-t:ℕ):ℝ) - (1 - fdl_h n q j) := by
  rw [← fdl_masaTotal hp ht, ← fdl_masaLinea hp hj, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun S' _ => ?_
  split_ifs <;> ring

/-- Cambio de la coordenada firmada de la línea j en la jugada (r, k): nulo si la jugada la congela;
si no, pierde las casillas que toca la jugada y la referencia avanza un paso. -/
theorem fdl_cambio {n : ℕ} {D : DatosTC n} {s : Fin D.p → Bool} {j p' : ℕ}
    {I : Finset ℕ → Fin p'} {R : ℝ → Fin p' → ℝ}
    (hact : ∀ (π' : OrdenFila n) t' z', activaFirmada D s π' t' z' j =
      ∑ κ : Fin p', signoTramo s κ.val *
        (observaOblicua (tramoD π' t' z' j) I n κ - R (fraccion n t') κ))
    {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n} (hz : ParcialLegal π t z)
    (hj : j ∈ vivas π t z) {r : Fin n} (hr : r ∈ (filasRuta π t)ᶜ) (k : Fin n) :
    cambio (lineaVista D s j) (vista π (t,z)) (inserta π t z r k) =
      ∑ κ : Fin p', signoTramo s κ.val *
        (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ),
            (if j ∈ cuatro r k then (0:ℝ) else if Disjoint S (cuatro r k) then 0 else 1)) -
          (if j ∈ cuatro r k then (0:ℝ) else 1) *
            ((n:ℝ) * (R (fraccion n (t+1)) κ - R (fraccion n t) κ))) := by
  by_cases hc : j ∈ cuatro r k
  · rw [quietaLinea D s π ht z hz r k j hr (Or.inr hc)]
    simp [hc]
  simp only [hc, if_false, one_mul]
  obtain ⟨σ, h1, h2, h3⟩ := insertaVista π ht z r hr
  obtain ⟨_, hviv, _⟩ := lc_hijo ht h1 h2 k
  have hv' : j ∈ vivas σ (t+1) (coloca σ t ht z k) := by
    rw [hviv]
    exact mem_sdiff.mpr ⟨hj, hc⟩
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hT : tramoD σ (t+1) (coloca σ t ht z k) j =
      (tramoD π t z j).filter (fun S => Disjoint S (cuatro r k)) := by
    unfold tramoD
    rw [hviv]
    ext S
    simp only [mem_filter, memAtomo, subset_sdiff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  unfold ReinasFila.cambio
  rw [h3 k, leyLineaVista, leyLineaVista]
  dsimp only
  rw [lc_estaViva D s hv', lc_estaViva D s hj, hact, hact, hT, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  have hsum : (∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ),
      if Disjoint S (cuatro r k) then (0:ℝ) else 1) =
      ((((tramoD π t z j).filter (fun S => I S = κ)).card : ℕ) : ℝ) -
        (((((tramoD π t z j).filter (fun S => I S = κ)).filter
          (fun S => Disjoint S (cuatro r k))).card : ℕ) : ℝ) := by
    have e : ∀ S, (if Disjoint S (cuatro r k) then (0:ℝ) else 1) =
        if ¬ Disjoint S (cuatro r k) then 1 else 0 := fun S => by
      by_cases h : Disjoint S (cuatro r k) <;> simp [h]
    rw [sum_congr rfl (fun S _ => e S), sum_boole]
    have hc := filter_card_add_filter_neg_card_eq_card (s := (tramoD π t z j).filter
      (fun S => I S = κ)) (fun S => Disjoint S (cuatro r k))
    have hc' : (((((tramoD π t z j).filter (fun S => I S = κ)).filter
          (fun S => Disjoint S (cuatro r k))).card : ℕ) : ℝ) +
        (((((tramoD π t z j).filter (fun S => I S = κ)).filter
          (fun S => ¬ Disjoint S (cuatro r k))).card : ℕ) : ℝ) =
        ((((tramoD π t z j).filter (fun S => I S = κ)).card : ℕ) : ℝ) := by
      exact_mod_cast hc
    linarith
  have hcomm : ((tramoD π t z j).filter (fun S => Disjoint S (cuatro r k))).filter
      (fun S => I S = κ) = ((tramoD π t z j).filter (fun S => I S = κ)).filter
        (fun S => Disjoint S (cuatro r k)) := filter_comm _ _ _
  unfold observaOblicua
  rw [hsum, hcomm]
  field_simp
  ring

/-- Identidad exacta: suma de las derivas de la línea viva j sobre las filas libres. -/
theorem fdl_identidad {n : ℕ} {D : DatosTC n} {X : Proceso n} {s : Fin D.p → Bool} {j p' : ℕ}
    {I : Finset ℕ → Fin p'} {R : ℝ → Fin p' → ℝ}
    (hact : ∀ (π' : OrdenFila n) t' z', activaFirmada D s π' t' z' j =
      ∑ κ : Fin p', signoTramo s κ.val *
        (observaOblicua (tramoD π' t' z' j) I n κ - R (fraccion n t') κ))
    {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n} (hz : ParcialLegal π t z)
    {C c γ : ℝ} (hp : Perfil π t z (X.masas π t z) C c γ) (hj : j ∈ vivas π t z) :
    ∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (lineaVista D s j) (vista π (t,z))) r =
      ∑ κ : Fin p', signoTramo s κ.val *
        (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ),
            (∑ l ∈ S.erase j, (1 - fdl_h n (X.masas π t z) l) - 3 * X.masas π t z S)) -
          (((n-t:ℕ):ℝ) - (1 - fdl_h n (X.masas π t z) j)) *
            ((n:ℝ) * (R (fraccion n (t+1)) κ - R (fraccion n t) κ))) := by
  set q := X.masas π t z with hq
  set Δ : Fin p' → ℝ := fun κ => (n:ℝ) * (R (fraccion n (t+1)) κ - R (fraccion n t) κ) with hΔ
  set ind : Finset ℕ → Finset ℕ → ℝ := fun S S' =>
    if j ∈ S' then (0:ℝ) else if Disjoint S S' then 0 else 1 with hind
  set e : Finset ℕ → ℝ := fun S' => if j ∈ S' then (0:ℝ) else 1 with he
  have step1 : ∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (lineaVista D s j) (vista π (t,z))) r =
      ∑ S' ∈ fdl_cas n (vivas π t z), q S' * ∑ κ : Fin p', signoTramo s κ.val *
        (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ), ind S S') - e S' * Δ κ) := by
    unfold fila
    rw [← fdl_sumaCasillas π z (fun S' => q S' * ∑ κ : Fin p', signoTramo s κ.val *
        (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ), ind S S') - e S' * Δ κ))]
    refine sum_congr rfl fun r hr => sum_congr rfl fun k _ => ?_
    rw [fdl_cambio hact ht hz hj hr k]
  rw [step1]
  have step2 : ∀ S' ∈ fdl_cas n (vivas π t z), q S' * ∑ κ : Fin p', signoTramo s κ.val *
      (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ), ind S S') - e S' * Δ κ) =
      ∑ κ : Fin p', signoTramo s κ.val *
        (-(∑ S ∈ (tramoD π t z j).filter (fun S => I S = κ), q S' * ind S S') -
          (q S' * e S') * Δ κ) := by
    intro S' _
    rw [mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [← mul_sum]
    ring
  rw [sum_congr rfl step2, sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_neg_distrib, ← sum_mul, sum_comm,
    fdl_masaFuera hp ht.le hj]
  congr 2
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hS' := fdl_tramoCas (mem_filter.mp hS).1
  exact fdl_perdidas hp hS'.1 hS'.2

/-! ## De la identidad a la cota -/

/-- Vacancia prevista de una línea: u/U(x) en las oblicuas, nula en las axiales. -/
def fdl_v (n : ℕ) (x : ℝ) (l : ℕ) : ℝ := if 2*n ≤ l then vacRef n l x else 0

theorem fdl_abs4 (A B C D : ℝ) : |A - B + C + D| ≤ |A| + |B| + |C| + |D| := by
  calc |A - B + C + D| ≤ |A - B + C| + |D| := abs_add _ _
    _ ≤ |A - B| + |C| + |D| := by gcongr; exact abs_add _ _
    _ ≤ |A| + |B| + |C| + |D| := by gcongr; exact abs_sub _ _

/-- Cota de la identidad: vacancias previstas, masas de la línea y paso de la referencia. -/
theorem fdl_cota {m p' : ℕ} (s : Fin m → Bool) (T : Finset (Finset ℕ)) (I : Finset ℕ → Fin p')
    (j : ℕ) (h v : ℕ → ℝ) (q : Finset ℕ → ℝ) (W : ℝ) (Δ E : Fin p' → ℝ)
    (hE : ∀ κ, |∑ S ∈ T.filter (fun S => I S = κ), ∑ l ∈ S.erase j, (1 - v l) + W * Δ κ| ≤ E κ)
    (hq0 : ∀ S ∈ T, 0 ≤ q S) (hq1 : ∑ S ∈ T, q S = 1 - h j) (hh : 0 ≤ h j) :
    |∑ κ : Fin p', signoTramo s κ.val * (-(∑ S ∈ T.filter (fun S => I S = κ),
        (∑ l ∈ S.erase j, (1 - h l) - 3 * q S)) - (W - (1 - h j)) * Δ κ)| ≤
      ∑ κ, E κ + ∑ S ∈ T, ∑ l ∈ S.erase j, |v l - h l| + 3 + ∑ κ, |Δ κ| := by
  have hQ : 0 ≤ 1 - h j := hq1 ▸ sum_nonneg hq0
  refine (lc_sumaFirmada s Fin.val _).trans ?_
  have hκ : ∀ κ, |-(∑ S ∈ T.filter (fun S => I S = κ), (∑ l ∈ S.erase j, (1 - h l) - 3 * q S)) -
      (W - (1 - h j)) * Δ κ| ≤ E κ + ∑ S ∈ T.filter (fun S => I S = κ), ∑ l ∈ S.erase j, |v l - h l| +
        3 * ∑ S ∈ T.filter (fun S => I S = κ), q S + |Δ κ| := by
    intro κ
    set F := T.filter (fun S => I S = κ)
    have hs : ∀ S : Finset ℕ, ∑ l ∈ S.erase j, (1 - h l) =
        ∑ l ∈ S.erase j, (1 - v l) + ∑ l ∈ S.erase j, (v l - h l) := by
      intro S
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    have e : -(∑ S ∈ F, (∑ l ∈ S.erase j, (1 - h l) - 3 * q S)) - (W - (1 - h j)) * Δ κ =
        -(∑ S ∈ F, ∑ l ∈ S.erase j, (1 - v l) + W * Δ κ) -
          ∑ S ∈ F, ∑ l ∈ S.erase j, (v l - h l) + 3 * ∑ S ∈ F, q S + (1 - h j) * Δ κ := by
      simp only [hs, sum_sub_distrib, sum_add_distrib, mul_sum]
      ring
    rw [e]
    have h1 : |∑ S ∈ F, ∑ l ∈ S.erase j, (v l - h l)| ≤ ∑ S ∈ F, ∑ l ∈ S.erase j, |v l - h l| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => abs_sum_le_sum_abs _ _)
    have h2 : 0 ≤ ∑ S ∈ F, q S := sum_nonneg fun S hS => hq0 S (mem_filter.mp hS).1
    have h3 : |(1 - h j) * Δ κ| ≤ |Δ κ| := by
      rw [abs_mul, abs_of_nonneg hQ]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    refine (fdl_abs4 _ _ _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 * ∑ S ∈ F, q S)]
    linarith [hE κ]
  have hsum : ∑ κ : Fin p', (E κ + ∑ S ∈ T.filter (fun S : Finset ℕ => I S = κ),
      ∑ l ∈ S.erase j, |v l - h l| + 3 * ∑ S ∈ T.filter (fun S : Finset ℕ => I S = κ), q S + |Δ κ|) =
      ∑ κ, E κ + ∑ S ∈ T, ∑ l ∈ S.erase j, |v l - h l| + 3 * ∑ S ∈ T, q S + ∑ κ, |Δ κ| := by
    simp only [sum_add_distrib, ← mul_sum, sum_fiberwise]
  refine (sum_le_sum fun κ _ => hκ κ).trans ((le_of_eq hsum).trans ?_)
  rw [hq1]
  have : 3 * (1 - h j) ≤ 3 := by linarith
  linarith

/-- Error de las vacancias a lo largo de la línea: cada oblicua corta la línea a lo sumo una vez. -/
theorem fdl_errorVac {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ} (q : Peso) (x : ℝ) :
    ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j, |fdl_v n x l - fdl_h n q l| ≤
      ∑ l ∈ (vivas π t z).filter (fun l => 2*n ≤ l), |q {l} - vacRef n l x| := by
  set F : Finset ℕ → Finset ℕ := fun S => (S.erase j).filter (fun l => 2*n ≤ l) with hF
  have e1 : ∀ S, ∑ l ∈ S.erase j, |fdl_v n x l - fdl_h n q l| =
      ∑ l ∈ F S, |q {l} - vacRef n l x| := by
    intro S
    rw [hF, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    unfold fdl_v fdl_h
    split_ifs
    · exact abs_sub_comm _ _
    · simp
  simp only [e1]
  have hdis : (↑(tramoD π t z j) : Set (Finset ℕ)).PairwiseDisjoint F := by
    intro S hS S' hS' hne
    rw [Function.onFun, disjoint_left]
    intro l hl hl'
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨hS1', hjS'⟩ := fdl_tramoCas hS'
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    obtain ⟨i', c', rfl⟩ := fdl_celda hS1'
    have hne' : (i, c) ≠ (i', c') := fun e => hne (by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e1, e2])
    have hcard := encuentro i c i' c' hne'
    have hl1 := mem_erase.mp (mem_filter.mp hl).1
    have hl2 := mem_erase.mp (mem_filter.mp hl').1
    have hsub : ({l, j} : Finset ℕ) ⊆ cuatro i c ∩ cuatro i' c' := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨hl1.2, hl2.2⟩
      · exact mem_inter.mpr ⟨hjS, hjS'⟩
    have h2 := card_le_card hsub
    rw [card_pair hl1.1] at h2
    omega
  rw [← sum_biUnion hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro l hl
  obtain ⟨S, hS, hlS⟩ := mem_biUnion.mp hl
  obtain ⟨hS1, _⟩ := fdl_tramoCas hS
  have hl' := mem_filter.mp hlS
  exact mem_filter.mpr ⟨(memAtomo.mp (mem_filter.mp hS1).1).1 (mem_of_mem_erase hl'.1), hl'.2⟩

theorem fdl_fraccion {n t : ℕ} (ht : t < n) :
    0 < fraccion n t ∧ fraccion n t ≤ 1 ∧ ((n-t:ℕ):ℝ) = n * fraccion n t ∧
      fraccion n (t+1) = fraccion n t - 1/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1:ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n - t by omega)
  have h2 : ((n-t:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n t)
  have h3 : ((n-(t+1):ℕ):ℝ) = ((n-t:ℕ):ℝ) - 1 := by
    rw [show n - t = (n - (t+1)) + 1 by omega]
    push_cast
    ring
  unfold fraccion
  refine ⟨by positivity, (div_le_one hn).mpr h2, by field_simp, ?_⟩
  rw [h3]
  field_simp

/-- Cota de la deriva de una línea viva, con los datos de su tipo: vacancias a y b del integrando,
intervalos [α κ, β κ], posición de cada casilla y referencia integral. -/
theorem fdl_lineaGeneral {n : ℕ} {D : DatosTC n} {X : Proceso n} {s : Fin D.p → Bool} {j p' : ℕ}
    {I : Finset ℕ → Fin p'} {R : ℝ → Fin p' → ℝ}
    (hact : ∀ (π' : OrdenFila n) t' z', activaFirmada D s π' t' z' j =
      ∑ κ : Fin p', signoTramo s κ.val *
        (observaOblicua (tramoD π' t' z' j) I n κ - R (fraccion n t') κ))
    {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n} (hz : ParcialLegal π t z)
    {C c γ : ℝ} (hp : Perfil π t z (X.masas π t z) C c γ) (hj : j ∈ vivas π t z)
    {lam τ : ℝ} (hlam : 0 ≤ lam) {a b : ℝ → ℝ} (ha : ∀ y, 0 ≤ a y ∧ a y ≤ 1)
    (hb : ∀ y, 0 ≤ b y ∧ b y ≤ 1) (hca : Continuous a) (hcb : Continuous b)
    (α β : Fin p' → ℝ) (pos : Finset ℕ → ℝ)
    (hαβ : ∀ κ, α κ ≤ β κ) (hlen : ∑ κ, (β κ - α κ) ≤ 1)
    (hlip : ∀ κ, ∀ y ∈ Set.Icc (α κ) (β κ), |a y - a (α κ)| ≤ lam ∧ |b y - b (α κ)| ≤ lam)
    (hpos : ∀ S ∈ tramoD π t z j, pos S ∈ Set.Icc (α (I S)) (β (I S)))
    (hψ : ∀ S ∈ tramoD π t z j, ∑ l ∈ S.erase j, (1 - fdl_v n (fraccion n t) l) =
      fdl_psi (a (pos S)) (b (pos S)) (fraccion n t))
    (hR : ∀ κ, R (fraccion n t) κ = ∫ y in α κ..β κ, fdl_P (a y) (b y) (fraccion n t))
    (hR' : ∀ κ, R (fraccion n (t+1)) κ = ∫ y in α κ..β κ, fdl_P (a y) (b y) (fraccion n t - 1/n))
    (hRsum : ∑ κ, R (fraccion n t) κ ≤ 1)
    (hΔ : ∑ κ, |R (fraccion n t) κ - R (fraccion n (t+1)) κ| ≤ 3 / n)
    (hτ1 : ∑ κ, |observaOblicua (tramoD π t z j) I n κ - R (fraccion n t) κ| ≤ τ) (hτ : τ ≤ 1) :
    |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (lineaVista D s j) (vista π (t,z))) r| ≤
      6 * lam * n / fraccion n t + 3 * n * τ +
        ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j, |fdl_v n (fraccion n t) l - fdl_h n (X.masas π t z) l| +
          11 := by
  have hn : 0 < n := by omega
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hx0, hx1, hW, _⟩ := fdl_fraccion ht
  set x := fraccion n t with hxdef
  set q := X.masas π t z with hqdef
  set T := tramoD π t z j with hTdef
  rw [fdl_identidad hact ht hz hp hj]
  have hq0 : ∀ S ∈ T, 0 ≤ q S := fun S hS => (hp.pos S (mem_filter.mp hS).1).le
  have hq1 : ∑ S ∈ T, q S = 1 - fdl_h n q j := by
    rw [← fdl_masaLinea hp hj]
    congr 1
    ext S
    simp only [hTdef, tramoD, fdl_cas, mem_filter]
    tauto
  have hh : 0 ≤ fdl_h n q j := by
    unfold fdl_h
    split_ifs with h2
    · exact (hp.pos {j} (memAtomo.mpr ⟨singleton_subset_iff.mpr hj,
        .inr ⟨j, h2, fdl_seis hj, rfl⟩⟩)).le
    · exact le_rfl
  set N : Fin p' → ℝ := fun κ => (((T.filter (fun S => I S = κ)).card : ℕ) : ℝ) with hN
  set E : Fin p' → ℝ := fun κ => (2*lam/x) * (N κ + n * R x κ) + 3 * |N κ - n * R x κ| +
    5 * (β κ - α κ) with hE
  have hEκ : ∀ κ, |∑ S ∈ T.filter (fun S => I S = κ), ∑ l ∈ S.erase j, (1 - fdl_v n x l) +
      ((n-t:ℕ):ℝ) * ((n:ℝ) * (R (fraccion n (t+1)) κ - R x κ))| ≤ E κ := by
    intro κ
    have hTκ : ∀ S ∈ T.filter (fun S => I S = κ), pos S ∈ Set.Icc (α κ) (β κ) := by
      intro S hS
      have h1 := hpos S (mem_filter.mp hS).1
      rwa [(mem_filter.mp hS).2] at h1
    have h := fdl_tramo hn hx0 hx1 ha hb hca hcb (hαβ κ) (hlip κ) (T.filter (fun S => I S = κ)) pos hTκ
    rw [sum_congr rfl fun S hS => hψ S (mem_filter.mp hS).1, hW, hR κ, hR' κ]
    refine h.trans (le_of_eq ?_)
    simp only [hE, hN, hR κ]
  refine (fdl_cota s T I j (fdl_h n q) (fdl_v n x) q ((n-t:ℕ):ℝ)
    (fun κ => (n:ℝ) * (R (fraccion n (t+1)) κ - R x κ)) E hEκ hq0 hq1 hh).trans ?_
  -- Suma de las cotas por intervalo.
  have hobs : ∀ κ, observaOblicua T I n κ = N κ / n := fun κ => rfl
  have hD : ∑ κ, |N κ - n * R x κ| ≤ n * τ := by
    have e : ∀ κ, |N κ - n * R x κ| = n * |observaOblicua T I n κ - R x κ| := by
      intro κ
      rw [hobs, ← abs_of_pos hnp, ← abs_mul, abs_of_pos hnp]
      congr 1
      field_simp
    rw [sum_congr rfl fun κ _ => e κ, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hτ1 hnp.le
  have hNs : ∑ κ, (N κ + n * R x κ) ≤ n * τ + 2 * n := by
    have h1 : ∀ κ, N κ + n * R x κ ≤ |N κ - n * R x κ| + 2 * (n * R x κ) := by
      intro κ
      have := le_abs_self (N κ - n * R x κ)
      linarith
    calc _ ≤ ∑ κ, (|N κ - n * R x κ| + 2 * (n * R x κ)) := sum_le_sum fun κ _ => h1 κ
      _ = ∑ κ, |N κ - n * R x κ| + 2 * (n * ∑ κ, R x κ) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ n * τ + 2 * (n * 1) := by
          gcongr
      _ = n * τ + 2 * n := by ring
  have hτ0 : 0 ≤ τ := (sum_nonneg fun κ _ => abs_nonneg _).trans hτ1
  have hlx : 0 ≤ 2 * lam / x := by positivity
  have hEs : ∑ κ, E κ ≤ 6 * lam * n / x + 3 * n * τ + 5 := by
    have e : ∑ κ, E κ = (2*lam/x) * ∑ κ, (N κ + n * R x κ) + 3 * ∑ κ, |N κ - n * R x κ| +
        5 * ∑ κ, (β κ - α κ) := by
      simp only [hE, sum_add_distrib, ← mul_sum]
    rw [e]
    have h1 : (2*lam/x) * ∑ κ, (N κ + n * R x κ) ≤ (2*lam/x) * (n * τ + 2 * n) :=
      mul_le_mul_of_nonneg_left hNs hlx
    have h2 : (2*lam/x) * (n * τ + 2 * n) ≤ (2*lam/x) * (3 * n) := by
      apply mul_le_mul_of_nonneg_left _ hlx
      nlinarith
    have h3 : (2*lam/x) * (3 * n) = 6 * lam * n / x := by ring
    nlinarith
  have hΔs : ∑ κ, |(n:ℝ) * (R (fraccion n (t+1)) κ - R x κ)| ≤ 3 := by
    have e : ∀ κ, |(n:ℝ) * (R (fraccion n (t+1)) κ - R x κ)| =
        n * |R x κ - R (fraccion n (t+1)) κ| := by
      intro κ
      rw [abs_mul, abs_of_pos hnp, abs_sub_comm]
    rw [sum_congr rfl fun κ _ => e κ, ← mul_sum]
    calc (n:ℝ) * _ ≤ n * (3 / n) := mul_le_mul_of_nonneg_left hΔ hnp.le
      _ = 3 := by field_simp
  linarith

/-! ## Datos físicos de una línea -/

theorem fdl_recorteLip (y y' : ℝ) : |recorteUnidad y - recorteUnidad y'| ≤ |y - y'| := by
  unfold recorteUnidad
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-- Las vacancias de referencia son Lipschitz, en las dos ramas de la elección del perfil. -/
theorem fdl_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ y y' : ℝ,
    |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'| := by
  by_cases h : ∃ f, EsPerfilUno f
  · obtain ⟨K, -, -, hD, hA⟩ := h.choose_spec.lipschitz
    have e : perfilFisico = h.choose := by unfold perfilFisico; rw [dif_pos h]
    refine ⟨K, K.2, fun y y' => ⟨?_, ?_⟩⟩
    · unfold vacDif
      rw [e]
      refine (fdl_recorteLip _ _).trans ?_
      have := hD.dist_le_mul y y'
      simpa [Real.dist_eq] using this
    · unfold vacSum
      rw [e]
      refine (fdl_recorteLip _ _).trans ?_
      have := hA.dist_le_mul y y'
      simpa [Real.dist_eq] using this
  · refine ⟨0, le_rfl, fun y y' => ?_⟩
    have e : perfilFisico = perfilTrivial := by unfold perfilFisico; rw [dif_neg h]
    simp [vacDif, vacSum, e, perfilTrivial]

/-- Valor de la mezcla de monomios: x^a ∏ (u + x(1 − u)). -/
theorem fdl_coefPoli {ι : Type} (a d : ℕ) (s : Finset ι) (u : ι → ℝ) (x : ℝ)
    (h : a + s.card ≤ d) :
    ∑ k : Fin (d+1), coefMonomios a s u k.val * x ^ k.val =
      x ^ a * ∏ i ∈ s, (u i + x * (1 - u i)) := by
  have h1 : ∏ i ∈ s, (u i + x * (1 - u i)) = ∏ i ∈ s, (x * (1 - u i) + u i) :=
    prod_congr rfl fun i _ => by ring
  rw [h1, prod_add, mul_sum]
  have hg : ∀ S ∈ s.powerset, (fun S : Finset ι => a + S.card) S ∈ range (d+1) := by
    intro S hS
    have := card_le_card (mem_powerset.mp hS)
    simp only [mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun k => coefMonomios a s u k * x ^ k) (d+1),
    ← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun k _ => ?_
  unfold coefMonomios
  split_ifs with hak
  · rw [sum_mul, powersetCard_eq_filter]
    refine sum_congr ?_ fun S hS => ?_
    · ext S
      simp only [mem_filter]
      exact and_congr_right fun _ => by omega
    · have hk : a + S.card = k := (mem_filter.mp hS).2
      rw [prod_mul_distrib, prod_const, ← hk, pow_add]
      ring
  · rw [zero_mul]
    symm
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter] at hS
    omega

/-- La referencia de una mezcla axial es la integral de x U_D U_A. -/
theorem fdl_refMezcla {α β : ℝ} {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (w : Fin (3+1) → ℝ)
    (hw : ∀ d, w d = ∫ c in α..β, coefMonomios 1 (univ : Finset Bool)
      (fun e => if e then vacSum (B c) else vacDif (A c)) d.val) (x : ℝ) :
    ∑ d, w d * x ^ d.val = ∫ c in α..β, fdl_P (vacDif (A c)) (vacSum (B c)) x := by
  simp only [hw]
  rw [← sum_congr rfl fun d _ => intervalIntegral.integral_mul_const _ _,
    ← intervalIntegral.integral_finset_sum]
  · refine intervalIntegral.integral_congr fun c _ => ?_
    rw [fdl_coefPoli 1 3 _ _ x (by simp), Fintype.prod_bool]
    simp only [if_true, Bool.false_eq_true, if_false, pow_one]
    unfold fdl_P fdl_U
    ring
  · intro d _
    refine ((fm_contCoef 1 (univ : Finset Bool) (fun c e => if e then vacSum (B c)
      else vacDif (A c)) (fun e => ?_) d.val).mul continuous_const).intervalIntegrable _ _
    cases e
    · simp only [Bool.false_eq_true, if_false]
      exact fm_contVacDif.comp hA
    · simp only [if_true]
      exact fm_contVacSum.comp hB

theorem fdl_contTrans (n j : ℕ) : Continuous (vacTransversal n j) := by
  unfold vacTransversal
  split_ifs
  · exact fm_contVacSum.comp ((continuous_const.mul continuous_id).sub continuous_const)
  · exact fm_contVacDif.comp ((continuous_const.mul continuous_id).sub continuous_const)

/-- El objetivo de un tramo de oblicua es la integral de x² U de la transversal. -/
theorem fdl_refObl {m n j : ℕ} (κ : Fin (m+1)) (x : ℝ) :
    objetivo (oblicuaFis m n j) x κ = ∫ y in segIni m n j κ.val..segFin m n j κ.val,
      fdl_P 0 (vacTransversal n j y) x := by
  have hg := (guardasFisicas m n).2.2.2 j
  unfold objetivo
  rw [hg.1, hg.2]
  unfold longOblicua vacOblicua
  have e : ∀ y, fdl_P 0 (vacTransversal n j y) x = (x^2 - x^3) * vacTransversal n j y + x^3 := by
    intro y; unfold fdl_P fdl_U; ring
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · exact (continuous_const.mul (fdl_contTrans n j)).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

theorem fdl_sumaRef {ι : Type} [Fintype ι] {d : ℕ} {A : ℝ} (W : Mezcla ι d A) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∑ i, referencia W x i ≤ A := by
  refine le_trans (sum_le_sum fun i _ => ?_) W.total
  unfold referencia
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (W.positiva i k) (pow_le_one₀ hx0 hx1)

theorem fdl_sumaObj (P : ReinasTrayecto.Particion) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ κ, objetivo P x κ ≤ 1 := by
  refine le_trans (sum_le_sum fun κ _ => ?_) P.total
  unfold objetivo
  have h1 := P.inf κ
  have h2 := P.sup κ
  have h3 : P.u κ + x * (P.l κ - P.u κ) ≤ P.l κ := by nlinarith
  have h4 : 0 ≤ P.u κ + x * (P.l κ - P.u κ) := by nlinarith
  have h5 : x^2 ≤ 1 := by nlinarith
  nlinarith

theorem fdl_congeladaViva {n : ℕ} (D : DatosTC n) {π : OrdenFila n} {t : ℕ} {z : Posicion n}
    {j : ℕ} (hv : j ∈ vivas π t z) : congelada D π t z j = activaTC D π t z j := by
  cases t with
  | zero => rfl
  | succ t =>
    show (if j ∈ vivas π (t+1) z then activaTC D π (t+1) z j
      else congelada D π t (restringe π t z) j) = _
    rw [if_pos hv]

/-- La discrepancia de una línea viva no supera la total. -/
theorem fdl_activaTotal {n : ℕ} (D : DatosTC n) {π : OrdenFila n} {t : ℕ} {z : Posicion n}
    {j : ℕ} (hl : j ∈ lineas n) (hv : j ∈ vivas π t z) : activaTC D π t z j ≤ totalTC D π t z := by
  rw [← fdl_congeladaViva D hv]
  have hpico := (picoLe (S := lineas n) (f := congelada D π t z)).mp le_rfl
  have h1 := hpico.2 j hl
  have hm : 0 ≤ marginal D π t z := by
    unfold marginal errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ ∑ T, parcela D π t z T := by
    refine sum_nonneg fun _ _ => ?_
    unfold parcela errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  unfold totalTC comun
  linarith

/-- Suma de 1 − v sobre las cuatro líneas de una casilla. -/
theorem fdl_sumaCasilla {n : ℕ} (x : ℝ) (i c : Fin n) :
    ∑ l ∈ cuatro i c, (1 - fdl_v n x l) =
      4 - fdl_f (vacDif (((i:ℝ) - c) / n)) x - fdl_f (vacSum (((i:ℝ) + c + 1) / n)) x := by
  have hi := i.isLt
  have hc := c.isLt
  have h1 : fdl_v n x i = 0 := by unfold fdl_v; rw [if_neg (by omega)]
  have h2 : fdl_v n x (n + c) = 0 := by unfold fdl_v; rw [if_neg (by omega)]
  have h3 : fdl_v n x (2*n + (ReinasEnergia.idD i c).val) = fdl_f (vacDif (((i:ℝ) - c) / n)) x := by
    have hd : (ReinasEnergia.idD i c).val = n + i.val - c.val := rfl
    unfold fdl_v
    rw [if_pos (by omega)]
    unfold vacRef vacLinea coordOblicua
    rw [if_pos (by omega), if_pos (by omega)]
    have e : (((2*n + (ReinasEnergia.idD i c).val : ℕ) : ℝ) - 3*n) / n = ((i:ℝ) - c) / n := by
      rw [hd]
      push_cast [Nat.cast_sub (by omega : c.val ≤ n + i.val)]
      ring
    rw [e]
    rfl
  have h4 : fdl_v n x (4*n + (ReinasEnergia.idA i c).val) =
      fdl_f (vacSum (((i:ℝ) + c + 1) / n)) x := by
    have hd : (ReinasEnergia.idA i c).val = i.val + c.val + 1 := rfl
    unfold fdl_v
    rw [if_pos (by omega)]
    unfold vacRef vacLinea coordOblicua
    rw [if_neg (by omega), if_neg (by omega)]
    have e : (((4*n + (ReinasEnergia.idA i c).val : ℕ) : ℝ) - 4*n) / n = ((i:ℝ) + c + 1) / n := by
      rw [hd]
      push_cast
      ring
    rw [e]
    rfl
  have hd : (ReinasEnergia.idD i c).val = n + i.val - c.val := rfl
  have ha : (ReinasEnergia.idA i c).val = i.val + c.val + 1 := rfl
  unfold cuatro
  rw [sum_insert, sum_insert, sum_insert, sum_singleton, h1, h2, h3, h4]
  · ring
  · simp only [mem_singleton]; omega
  · simp only [mem_insert, mem_singleton]; omega
  · simp only [mem_insert, mem_singleton]; omega

/-! ## Líneas axiales -/

theorem fdl_oscila {K w y α : ℝ} (hK0 : 0 ≤ K) (hy0 : 0 ≤ y - α) (hw : y - α ≤ w) (s : ℝ)
    (hs : |s| ≤ 2) : K * |s * (y - α)| ≤ 2 * K * w := by
  rw [abs_mul, abs_of_nonneg hy0]
  have h1 : |s| * (y - α) ≤ 2 * w := by nlinarith [abs_nonneg s]
  nlinarith

/-- Deriva de una fila o columna viva de la partición física. -/
theorem fdl_axial {m n : ℕ} (Λ : Lazos) (J : ℕ) (s : Fin (Dfis m n).p → Bool) {j : ℕ}
    (hj2 : j < 2*n) {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n}
    (hz : ParcialLegal π t z) {C c γ : ℝ}
    (hp : Perfil π t z ((procesoFisico Λ m J n).masas π t z) C c γ) (hj : j ∈ vivas π t z)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y y' : ℝ, |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|)
    {τ : ℝ} (hτ1 : activaTC (Dfis m n) π t z j ≤ τ) (hτ : τ ≤ 1) :
    |∑ r ∈ (filasRuta π t)ᶜ, fila (procesoFisico Λ m J n) π t z
        (cambio (lineaVista (Dfis m n) s j) (vista π (t,z))) r| ≤
      6 * (2 * K / ((m:ℝ) + 1)) * n / fraccion n t + 3 * n * τ +
        ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j,
          |fdl_v n (fraccion n t) l - fdl_h n ((procesoFisico Λ m J n).masas π t z) l| + 11 := by
  have hn : 0 < n := by omega
  obtain ⟨hx0, hx1, _, hx'⟩ := fdl_fraccion ht
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hlam : 0 ≤ 2 * K / ((m:ℝ) + 1) := by positivity
  have hact : ∀ (π' : OrdenFila n) t' z', activaFirmada (Dfis m n) s π' t' z' j =
      ∑ κ : Fin (Dfis m n).p, signoTramo s κ.val *
        (observaOblicua (tramoD π' t' z' j) ((Dfis m n).indice j) n κ -
          referencia ((Dfis m n).F j) (fraccion n t') κ) := by
    intro π' t' z'
    unfold activaFirmada
    rw [if_pos hj2]
  have hαβ : ∀ κ : Fin (Dfis m n).p, extremo m κ.val ≤ extremo m (κ.val + 1) := fun κ => by
    rw [fm_extremoPaso]; linarith [fm_unoPos m]
  have hlen : ∑ κ : Fin (Dfis m n).p, (extremo m (κ.val + 1) - extremo m κ.val) ≤ 1 := by
    have e : ∀ κ : Fin (Dfis m n).p, extremo m (κ.val + 1) - extremo m κ.val = 1 / ((m:ℝ)+1) :=
      fun κ => by rw [fm_extremoPaso]; ring
    rw [sum_congr rfl fun κ _ => e κ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    show (((m+1 : ℕ) : ℝ)) * (1 / ((m:ℝ)+1)) ≤ 1
    push_cast
    rw [mul_one_div_cancel hm1.ne']
  have hRsum : ∑ κ, referencia ((Dfis m n).F j) (fraccion n t) κ ≤ 1 :=
    fdl_sumaRef _ hx0.le hx1
  have hΔ : ∑ κ, |referencia ((Dfis m n).F j) (fraccion n t) κ -
      referencia ((Dfis m n).F j) (fraccion n (t+1)) κ| ≤ 3 / n := by
    have := mezcla ((Dfis m n).F j) ht
    simpa using this
  have hτ1' : ∑ κ, |observaOblicua (tramoD π t z j) ((Dfis m n).indice j) n κ -
      referencia ((Dfis m n).F j) (fraccion n t) κ| ≤ τ := by
    refine le_trans (le_of_eq ?_) hτ1
    unfold activaTC errorPart
    rw [if_pos hj2]
  have hg := (guardasFisicas m n).2.2.1 j
  have hlip : ∀ (A B : ℝ → ℝ) (sA sB : ℝ), |sA| ≤ 2 → |sB| ≤ 2 →
      (∀ y y', A y - A y' = sA * (y - y')) → (∀ y y', B y - B y' = sB * (y - y')) →
      ∀ κ : Fin (Dfis m n).p, ∀ y ∈ Set.Icc (extremo m κ.val) (extremo m (κ.val + 1)),
        |vacDif (A y) - vacDif (A (extremo m κ.val))| ≤ 2 * K / ((m:ℝ) + 1) ∧
        |vacSum (B y) - vacSum (B (extremo m κ.val))| ≤ 2 * K / ((m:ℝ) + 1) := by
    intro A B sA sB hsA hsB hA hB κ y hy
    have hw : y - extremo m κ.val ≤ 1 / ((m:ℝ)+1) := by
      have := hy.2
      rw [fm_extremoPaso] at this
      linarith
    have hy0 : 0 ≤ y - extremo m κ.val := by linarith [hy.1]
    have e : 2 * K * (1 / ((m:ℝ)+1)) = 2 * K / ((m:ℝ) + 1) := by ring
    constructor
    · refine ((hK _ _).1).trans ?_
      rw [hA, ← e]
      exact fdl_oscila hK0 hy0 hw sA hsA
    · refine ((hK _ _).2).trans ?_
      rw [hB, ← e]
      exact fdl_oscila hK0 hy0 hw sB hsB
  by_cases hjn : j < n
  · -- Fila j: posición por la columna de la casilla.
    have hR : ∀ (κ : Fin (Dfis m n).p) (x' : ℝ), referencia ((Dfis m n).F j) x' κ =
        ∫ y in extremo m κ.val..extremo m (κ.val + 1),
          fdl_P (vacDif (centroCasilla n j - y)) (vacSum (centroCasilla n j + y)) x' := by
      intro κ x'
      show referencia (axialFis m n j) x' κ = _
      unfold referencia
      rw [hg]
      exact fdl_refMezcla (A := fun c => centroCasilla n j - c) (B := fun c => centroCasilla n j + c)
        (continuous_const.sub continuous_id) (continuous_const.add continuous_id)
        (pesoAxial m n j κ) (fun d => by unfold pesoAxial; rw [if_pos hjn]) x'
    refine fdl_lineaGeneral (p' := (Dfis m n).p) (I := (Dfis m n).indice j)
      (R := fun x κ => referencia ((Dfis m n).F j) x κ)
      (a := fun y => vacDif (centroCasilla n j - y)) (b := fun y => vacSum (centroCasilla n j + y))
      hact ht hz hp hj hlam (fun y => fm_vacDif _) (fun y => fm_vacSum _)
      (fm_contVacDif.comp (continuous_const.sub continuous_id))
      (fm_contVacSum.comp (continuous_const.add continuous_id))
      (fun κ => extremo m κ.val) (fun κ => extremo m (κ.val + 1))
      (fun S => centroCasilla n (colDe n S)) hαβ hlen
      (hlip (fun y => centroCasilla n j - y) (fun y => centroCasilla n j + y) (-1) 1
        (by norm_num) (by norm_num) (fun y y' => by ring) (fun y y' => by ring))
      ?_ ?_ (fun κ => hR κ _) (fun κ => by rw [← hx']; exact hR κ _) hRsum hΔ hτ1' hτ
    · intro S hS
      obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
      obtain ⟨i, c', rfl⟩ := fdl_celda hS1
      have hc := fm_centro c'.isLt
      have e : (Dfis m n).indice j (cuatro i c') = tramoDe m (centroCasilla n c'.val) := by
        show indiceTramo m n j (cuatro i c') = _
        unfold indiceTramo
        rw [if_pos hjn, fm_colDe]
      show centroCasilla n (colDe n (cuatro i c')) ∈ Set.Icc
        (extremo m ((Dfis m n).indice j (cuatro i c')).val)
        (extremo m (((Dfis m n).indice j (cuatro i c')).val + 1))
      rw [e, fm_colDe]
      have h := (fm_tramoDe hc.1.le hc.2 (tramoDe m (centroCasilla n c'.val))).mp rfl
      exact ⟨h.1, h.2.le⟩
    · intro S hS
      obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
      obtain ⟨i, c', rfl⟩ := fdl_celda hS1
      have hi : (⟨j, hjn⟩ : Fin n) = i := (filasOriginales i c' ⟨j, hjn⟩).mp hjS
      have hij : (j:ℝ) = (i:ℝ) := by rw [← hi]
      have hvj : fdl_v n (fraccion n t) j = 0 := by unfold fdl_v; rw [if_neg (by omega)]
      show ∑ l ∈ (cuatro i c').erase j, (1 - fdl_v n (fraccion n t) l) =
        fdl_psi (vacDif (centroCasilla n j - centroCasilla n (colDe n (cuatro i c'))))
          (vacSum (centroCasilla n j + centroCasilla n (colDe n (cuatro i c')))) (fraccion n t)
      rw [sum_erase_eq_sub hjS, fdl_sumaCasilla, hvj, fm_colDe]
      have e1 : centroCasilla n j - centroCasilla n c'.val = ((i:ℝ) - c') / n := by
        unfold centroCasilla; rw [hij]; ring
      have e2 : centroCasilla n j + centroCasilla n c'.val = ((i:ℝ) + c' + 1) / n := by
        unfold centroCasilla; rw [hij]; ring
      rw [e1, e2]
      unfold fdl_psi
      ring
  · -- Columna j − n: posición por la fila de la casilla.
    have hc0 : j - n < n := by omega
    have hR : ∀ (κ : Fin (Dfis m n).p) (x' : ℝ), referencia ((Dfis m n).F j) x' κ =
        ∫ y in extremo m κ.val..extremo m (κ.val + 1),
          fdl_P (vacDif (y - centroCasilla n (j - n))) (vacSum (y + centroCasilla n (j - n))) x' := by
      intro κ x'
      show referencia (axialFis m n j) x' κ = _
      unfold referencia
      rw [hg]
      exact fdl_refMezcla (A := fun c => c - centroCasilla n (j - n))
        (B := fun c => c + centroCasilla n (j - n))
        (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
        (pesoAxial m n j κ) (fun d => by unfold pesoAxial; rw [if_neg hjn, if_pos hj2]) x'
    refine fdl_lineaGeneral (p' := (Dfis m n).p) (I := (Dfis m n).indice j)
      (R := fun x κ => referencia ((Dfis m n).F j) x κ)
      (a := fun y => vacDif (y - centroCasilla n (j - n)))
      (b := fun y => vacSum (y + centroCasilla n (j - n)))
      hact ht hz hp hj hlam (fun y => fm_vacDif _) (fun y => fm_vacSum _)
      (fm_contVacDif.comp (continuous_id.sub continuous_const))
      (fm_contVacSum.comp (continuous_id.add continuous_const))
      (fun κ => extremo m κ.val) (fun κ => extremo m (κ.val + 1))
      (fun S => centroCasilla n (filaDe n S)) hαβ hlen
      (hlip (fun y => y - centroCasilla n (j - n)) (fun y => y + centroCasilla n (j - n)) 1 1
        (by norm_num) (by norm_num) (fun y y' => by ring) (fun y y' => by ring))
      ?_ ?_ (fun κ => hR κ _) (fun κ => by rw [← hx']; exact hR κ _) hRsum hΔ hτ1' hτ
    · intro S hS
      obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
      obtain ⟨i, c', rfl⟩ := fdl_celda hS1
      have hc := fm_centro i.isLt
      have e : (Dfis m n).indice j (cuatro i c') = tramoDe m (centroCasilla n i.val) := by
        show indiceTramo m n j (cuatro i c') = _
        unfold indiceTramo
        rw [if_neg hjn, fm_filaDe]
      show centroCasilla n (filaDe n (cuatro i c')) ∈ Set.Icc
        (extremo m ((Dfis m n).indice j (cuatro i c')).val)
        (extremo m (((Dfis m n).indice j (cuatro i c')).val + 1))
      rw [e, fm_filaDe]
      have h := (fm_tramoDe hc.1.le hc.2 (tramoDe m (centroCasilla n i.val))).mp rfl
      exact ⟨h.1, h.2.le⟩
    · intro S hS
      obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
      obtain ⟨i, c', rfl⟩ := fdl_celda hS1
      have hjS' : n + (⟨j - n, hc0⟩ : Fin n).val ∈ cuatro i c' := by
        show n + (j - n) ∈ cuatro i c'
        rw [show n + (j - n) = j by omega]
        exact hjS
      have hc' : (⟨j - n, hc0⟩ : Fin n) = c' := (colOriginal i c' ⟨j - n, hc0⟩).mp hjS'
      have hcj : ((j - n : ℕ) : ℝ) = (c':ℝ) := by rw [← hc']
      have hvj : fdl_v n (fraccion n t) j = 0 := by unfold fdl_v; rw [if_neg (by omega)]
      show ∑ l ∈ (cuatro i c').erase j, (1 - fdl_v n (fraccion n t) l) =
        fdl_psi (vacDif (centroCasilla n (filaDe n (cuatro i c')) - centroCasilla n (j - n)))
          (vacSum (centroCasilla n (filaDe n (cuatro i c')) + centroCasilla n (j - n))) (fraccion n t)
      rw [sum_erase_eq_sub hjS, fdl_sumaCasilla, hvj, fm_filaDe]
      have e1 : centroCasilla n i.val - centroCasilla n (j - n) = ((i:ℝ) - c') / n := by
        unfold centroCasilla; rw [hcj]; ring
      have e2 : centroCasilla n i.val + centroCasilla n (j - n) = ((i:ℝ) + c' + 1) / n := by
        unfold centroCasilla; rw [hcj]; ring
      rw [e1, e2]
      unfold fdl_psi
      ring

/-! ## Líneas oblicuas -/

theorem fdl_transLip {K : ℝ} (hK : ∀ y y' : ℝ,
    |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|)
    (n j : ℕ) (y y' : ℝ) :
    |vacTransversal n j y - vacTransversal n j y'| ≤ K * |2 * (y - y')| := by
  unfold vacTransversal
  split_ifs
  · refine (hK _ _).2.trans (le_of_eq ?_)
    congr 2
    ring
  · refine (hK _ _).1.trans (le_of_eq ?_)
    congr 2
    ring

/-- Deriva de una oblicua viva de la partición física. -/
theorem fdl_oblicua {m n : ℕ} (Λ : Lazos) (J : ℕ) (s : Fin (Dfis m n).p → Bool) {j : ℕ}
    (hjl : j ∈ lineas n) (hj2 : 2*n ≤ j) {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n}
    (hz : ParcialLegal π t z) {C c γ : ℝ}
    (hp : Perfil π t z ((procesoFisico Λ m J n).masas π t z) C c γ) (hj : j ∈ vivas π t z)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y y' : ℝ, |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|)
    {τ : ℝ} (hτ1 : activaTC (Dfis m n) π t z j ≤ τ) (hτ : τ ≤ 1) :
    |∑ r ∈ (filasRuta π t)ᶜ, fila (procesoFisico Λ m J n) π t z
        (cambio (lineaVista (Dfis m n) s j) (vista π (t,z))) r| ≤
      6 * (2 * K / ((m:ℝ) + 1)) * n / fraccion n t + 3 * n * τ +
        ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j,
          |fdl_v n (fraccion n t) l - fdl_h n ((procesoFisico Λ m J n).masas π t z) l| + 11 := by
  have hn : 0 < n := by omega
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hx0, hx1, _, hx'⟩ := fdl_fraccion ht
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hlam : 0 ≤ 2 * K / ((m:ℝ) + 1) := by positivity
  have hj2' : ¬ j < 2*n := by omega
  have hact : ∀ (π' : OrdenFila n) t' z', activaFirmada (Dfis m n) s π' t' z' j =
      ∑ κ : Fin ((Dfis m n).oblicua j).p, signoTramo s κ.val *
        (observaOblicua (tramoD π' t' z' j) ((Dfis m n).oblicua j).I n κ -
          objetivo ((Dfis m n).oblicua j) (fraccion n t') κ) := by
    intro π' t' z'
    unfold activaFirmada
    rw [if_neg hj2']
  have hR : ∀ (κ : Fin ((Dfis m n).oblicua j).p) (x' : ℝ), objetivo ((Dfis m n).oblicua j) x' κ =
      ∫ y in segIni m n j κ.val..segFin m n j κ.val, fdl_P 0 (vacTransversal n j y) x' :=
    fun κ x' => fdl_refObl (m := m) κ x'
  have hτ1' : ∑ κ, |observaOblicua (tramoD π t z j) ((Dfis m n).oblicua j).I n κ -
      objetivo ((Dfis m n).oblicua j) (fraccion n t) κ| ≤ τ := by
    refine le_trans (le_of_eq ?_) hτ1
    unfold activaTC
    rw [if_neg hj2']
    rfl
  refine fdl_lineaGeneral (p' := ((Dfis m n).oblicua j).p) (I := ((Dfis m n).oblicua j).I)
    (R := fun x κ => objetivo ((Dfis m n).oblicua j) x κ)
    (a := fun _ => 0) (b := vacTransversal n j)
    hact ht hz hp hj hlam (fun _ => ⟨le_rfl, zero_le_one⟩) (fun y => fm_vacTrans n j y)
    continuous_const (fdl_contTrans n j)
    (fun κ => segIni m n j κ.val) (fun κ => segFin m n j κ.val)
    (fun S => centroCasilla n (filaDe n S)) (fun κ => le_max_left _ _) ?_ ?_ ?_ ?_
    (fun κ => hR κ _) (fun κ => by rw [← hx']; exact hR κ _)
    (fdl_sumaObj _ hx0.le hx1) (pasoObjetivo _ ht) hτ1' hτ
  · -- Longitud total de los tramos.
    calc ∑ κ : Fin ((Dfis m n).oblicua j).p, (segFin m n j κ.val - segIni m n j κ.val)
        ≤ ∑ _κ : Fin ((Dfis m n).oblicua j).p, 1 / ((m:ℝ)+1) :=
          sum_le_sum fun κ _ => (fm_longOblicua m n j κ).2
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          show (((m+1 : ℕ) : ℝ)) * (1 / ((m:ℝ)+1)) = 1
          push_cast
          rw [mul_one_div_cancel hm1.ne']
  · -- Oscilación de la vacancia transversal en un tramo.
    intro κ y hy
    have hy0 : 0 ≤ y - segIni m n j κ.val := by linarith [hy.1]
    have hw : y - segIni m n j κ.val ≤ 1 / ((m:ℝ)+1) := by
      have h1 := (fm_longOblicua m n j κ).2
      have h2 : y ≤ segFin m n j κ.val := hy.2
      unfold longOblicua at h1
      linarith
    have e : 2 * K * (1 / ((m:ℝ)+1)) = 2 * K / ((m:ℝ) + 1) := by ring
    refine ⟨by simp only [sub_self, abs_zero]; exact hlam, ?_⟩
    refine (fdl_transLip hK n j _ _).trans ?_
    rw [← e]
    exact fdl_oscila hK0 hy0 hw 2 (by norm_num)
  · -- Posición de la casilla dentro de su tramo.
    intro S hS
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨i, c', rfl⟩ := fdl_celda hS1
    have hc := fm_centro i.isLt
    have hfr := fm_obliFila hjl hj2 hjS
    show centroCasilla n (filaDe n (cuatro i c')) ∈ Set.Icc
      (segIni m n j (tramoDe m (centroCasilla n (filaDe n (cuatro i c')))).val)
      (segFin m n j (tramoDe m (centroCasilla n (filaDe n (cuatro i c')))).val)
    rw [fm_filaDe]
    have h1 := (fm_tramoDe hc.1.le hc.2 (tramoDe m (centroCasilla n i.val))).mp rfl
    have h2 : inicioOblicua n j ≤ centroCasilla n i.val := (fm_centroEn hn).mpr hfr.1
    have h3 : centroCasilla n i.val < finOblicua n j := (fm_centroLt hn).mpr hfr.2
    have h4 := (fm_segmento m n j (tramoDe m (centroCasilla n i.val)).val
      (centroCasilla n i.val)).mpr ⟨h1, h2, h3⟩
    exact ⟨h4.1, h4.2.le⟩
  · -- Tasa de muerte: sólo cuenta la transversal.
    intro S hS
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨i, c', rfl⟩ := fdl_celda hS1
    have hmem := (fm_obliMem hjl hj2 i c').mp hjS
    show ∑ l ∈ (cuatro i c').erase j, (1 - fdl_v n (fraccion n t) l) =
      fdl_psi 0 (vacTransversal n j (centroCasilla n (filaDe n (cuatro i c')))) (fraccion n t)
    rw [sum_erase_eq_sub hjS, fdl_sumaCasilla, fm_filaDe]
    have hf0 : fdl_f 0 (fraccion n t) = 0 := by unfold fdl_f; rw [zero_div]
    have hvj : fdl_v n (fraccion n t) j = fdl_f (vacLinea n j) (fraccion n t) := by
      unfold fdl_v
      rw [if_pos hj2]
      rfl
    unfold fdl_psi
    rw [hf0, hvj]
    unfold vacLinea vacTransversal coordOblicua
    by_cases h4 : j < 4*n
    · rw [if_pos h4] at hmem
      simp only [if_pos h4]
      have hjr : (j:ℝ) = 3*n + i - c' := by
        have := congrArg (Nat.cast (R := ℝ)) hmem
        push_cast at this
        linarith
      have e1 : ((j:ℝ) - 3*n) / n = ((i:ℝ) - c') / n := by rw [hjr]; ring
      have e2 : 2 * centroCasilla n i.val - ((j:ℝ) - 3*n) / n = ((i:ℝ) + c' + 1) / n := by
        unfold centroCasilla
        rw [hjr]
        field_simp
        ring
      rw [e2, e1]
      ring
    · rw [if_neg h4] at hmem
      simp only [if_neg h4]
      have hjr : (j:ℝ) = 4*n + i + c' + 1 := by
        have := congrArg (Nat.cast (R := ℝ)) hmem
        push_cast at this
        linarith
      have e1 : ((j:ℝ) - 4*n) / n = ((i:ℝ) + c' + 1) / n := by rw [hjr]; ring
      have e2 : 2 * centroCasilla n i.val - ((j:ℝ) - 4*n) / n = ((i:ℝ) - c') / n := by
        unfold centroCasilla
        rw [hjr]
        field_simp
        ring
      rw [e2, e1]
      ring

/-! ## A5e′ -/

/-- Antes del corte quedan al menos b·n filas libres. -/
theorem fdl_corte {b : ℝ} {n t : ℕ} (ht : t < parada b n) :
    t < n ∧ b * n < ((n-t:ℕ):ℝ) := by
  unfold parada at ht
  refine ⟨by omega, ?_⟩
  have h1 : ⌈b * (n:ℝ)⌉₊ + 1 ≤ n - t := by omega
  have h2 : ((⌈b * (n:ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith [Nat.le_ceil (b * (n:ℝ))]

/-- Una línea viva: cota con la discrepancia total y el error medio de las vacancias. -/
theorem fdl_linea {m n : ℕ} (Λ : Lazos) (J : ℕ) (s : Fin (Dfis m n).p → Bool) {j : ℕ}
    (hjl : j ∈ lineas n) {π : OrdenFila n} {t : ℕ} (ht : t < n) {z : Posicion n}
    (hz : ParcialLegal π t z) {C c γ : ℝ}
    (hp : Perfil π t z ((procesoFisico Λ m J n).masas π t z) C c γ) (hj : j ∈ vivas π t z)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y y' : ℝ, |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|)
    (hτ : totalTC (Dfis m n) π t z ≤ 1) :
    |∑ r ∈ (filasRuta π t)ᶜ, fila (procesoFisico Λ m J n) π t z
        (cambio (lineaVista (Dfis m n) s j) (vista π (t,z))) r| ≤
      6 * (2 * K / ((m:ℝ) + 1)) * n / fraccion n t + 3 * n * totalTC (Dfis m n) π t z +
        n * errorVacancias n (vivas π t z) (fraccion n t) + 11 := by
  have hn : 0 < n := by omega
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hτ1 := fdl_activaTotal (Dfis m n) hjl hj
  have hE : ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j,
      |fdl_v n (fraccion n t) l - fdl_h n ((procesoFisico Λ m J n).masas π t z) l| ≤
      n * errorVacancias n (vivas π t z) (fraccion n t) := by
    refine (fdl_errorVac _ _).trans (le_of_eq ?_)
    unfold errorVacancias
    field_simp
    rfl
  have h : |∑ r ∈ (filasRuta π t)ᶜ, fila (procesoFisico Λ m J n) π t z
        (cambio (lineaVista (Dfis m n) s j) (vista π (t,z))) r| ≤
      6 * (2 * K / ((m:ℝ) + 1)) * n / fraccion n t + 3 * n * totalTC (Dfis m n) π t z +
        ∑ S ∈ tramoD π t z j, ∑ l ∈ S.erase j,
          |fdl_v n (fraccion n t) l - fdl_h n ((procesoFisico Λ m J n).masas π t z) l| + 11 := by
    by_cases hj2 : j < 2*n
    · exact fdl_axial Λ J s hj2 ht hz hp hj hK0 hK hτ1 hτ
    · exact fdl_oblicua Λ J s hjl (by omega) ht hz hp hj hK0 hK hτ1 hτ
  linarith

/-- A5e′. B3 y la estabilidad de las vacancias (P4) dan la deriva física de las líneas vivas. -/
theorem lineasDesdeVacancias : LeyLineasDesdeVacancias := by
  intro hB3 hP4 b hb0 hb1
  obtain ⟨M, ι, γ, -, -, -, -, hB⟩ := hB3
  obtain ⟨ρ₁, hρ₁, hB'⟩ := hB b hb0 hb1
  obtain ⟨A', ρ₂, hA', hρ₂, hP⟩ := hP4 b hb0 hb1
  obtain ⟨K, hK0, hK⟩ := fdl_lipschitz
  refine ⟨(3 + A') / b, min (min ρ₁ ρ₂) 1, by positivity, by positivity,
    fun ρ hρ hρle ε hε => ?_⟩
  have hρ1 : ρ ≤ ρ₁ := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρ₂ := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ 1 := hρle.trans (min_le_right _ _)
  obtain ⟨m₁, hm₁⟩ := hB' ρ hρ hρ1
  obtain ⟨m₂, hm₂⟩ := hP ρ hρ hρ2 (b * ε / 3) (by positivity)
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt (36 * K / (b^2 * ε))
  refine ⟨max (max m₁ m₂) m₃, fun m hm => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hm₁ m (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm))
  obtain ⟨N₂, hN₂⟩ := hm₂ m (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (33 / (b * ε))
  refine ⟨max (max N₁ N₂) N₃, fun n hn hn0 Λ J => ?_⟩
  intro j hjl s π t ht z hz _ hρt hjv
  obtain ⟨htn, hWb⟩ := fdl_corte ht
  have htp : t ≤ parada b n := ht.le
  have hrec := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)) hn0 π t htp z hz
    (by linarith)
  have hp : Perfil π t z ((procesoFisico Λ m J n).masas π t z) M ι γ := reconstruyeTC hrec
  have herr := hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)) hn0 π t htp z hz
    hρt
  have hτ0 := fe_totalNoNeg (Dfis m n) π t z
  have hτ1 : totalTC (Dfis m n) π t z ≤ 1 := by linarith
  have h := fdl_linea Λ J s hjl htn hz hp hjv hK0 hK hτ1
  -- Aritmética final.
  obtain ⟨hx0, hx1, hWx, _⟩ := fdl_fraccion htn
  set τ := totalTC (Dfis m n) π t z with hτdef
  set x := fraccion n t with hxdef
  set W := ((n-t:ℕ):ℝ) with hWdef
  set e := errorVacancias n (vivas π t z) x with hedef
  have hnp : (0:ℝ) < n := by exact_mod_cast hn0
  have hxb : b ≤ x := by
    rw [hWx] at hWb
    nlinarith
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hmK : 12 * K / (((m:ℝ) + 1) * b^2) ≤ ε / 3 := by
    have h3 : ((m₃:ℕ):ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_right _ _) hm)
    have h4 : 36 * K / (b^2 * ε) < (m:ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hN : 33 / (b * ε) < n := by
    have : ((N₃:ℕ):ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    linarith
  have hT1 : 6 * (2 * K / ((m:ℝ) + 1)) * n / x ≤ W * (ε / 3) := by
    have e1 : 6 * (2 * K / ((m:ℝ) + 1)) * n / x = W * (12 * K / (((m:ℝ) + 1) * x^2)) := by
      rw [hWx]
      field_simp
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hmK) (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hxb 2) hm1.le
  have hT2 : 3 * n * τ ≤ W * (3 / b * τ) := by
    have : (n:ℝ) * b ≤ W := by linarith
    rw [show W * (3 / b * τ) = 3 * (W / b) * τ by ring]
    apply mul_le_mul_of_nonneg_right _ hτ0
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_div_iff₀ hb0]
    exact this
  have hT3 : n * e ≤ W * (A' / b * τ + ε / 3) := by
    have h1 : (n:ℝ) * e ≤ n * (A' * τ + b * ε / 3) := mul_le_mul_of_nonneg_left herr hnp.le
    have h2 : (n:ℝ) * b ≤ W := by linarith
    have h3 : (n:ℝ) * (A' * τ) ≤ W * (A' / b * τ) := by
      rw [show W * (A' / b * τ) = (W / b) * (A' * τ) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ hb0]
      exact h2
    have h4 : (n:ℝ) * (b * ε / 3) ≤ W * (ε / 3) := by
      rw [show (n:ℝ) * (b * ε / 3) = (n * b) * (ε / 3) by ring]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hT4 : (11:ℝ) ≤ W * (ε / 3) := by
    have h1 : 33 < n * (b * ε) := by
      rw [div_lt_iff₀ (by positivity)] at hN
      linarith
    nlinarith
  calc _ ≤ 6 * (2 * K / ((m:ℝ) + 1)) * n / x + 3 * n * τ + n * e + 11 := h
    _ ≤ W * (ε / 3) + W * (3 / b * τ) + W * (A' / b * τ + ε / 3) + W * (ε / 3) := by
        linarith
    _ = W * ((3 + A') / b * τ + ε) := by ring

end
end ReinasFila.Fisico
