import ReinasContinuacion.B3Meta
import ReinasContinuacion.FisicoPuntos
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Raíz de Bethe, enlace y contracción (N2, N3 y N4)

Pruebas de tres leyes enunciadas en `B3Meta.lean` (parte N), todas incondicionales:

* N2 `leyRaizBethe : LeyRaizBethe`. Existencia por valor intermedio, unicidad porque t(1−t)³ crece en
  [0, 1/4] (cociente de diferencias `fp_factor`), y ≤ t ≤ 2y, y el desarrollo de segundo orden sin
  derivar la inversa: con a, b y t las raíces de y eˢ, y eˢ′ e y, a − b = y(eˢ − eˢ′)/Q(a,b) y
  t(1−t)/(1−4t) = y/Q(t,t), donde Q es el cociente de diferencias de t(1−t)³.
* N3 `enlaceMascara : LeyEnlaceMascara`. En las casillas, N2 y t ≤ t(1−t)/(1−4t); en las vacantes, la
  cota de segundo orden de la exponencial.
* N4 `contraccionMascara : LeyContraccionMascara`. Paso de Newton v ↦ v − Y F(v), con
  F(v)_j = Σ_{i ∋ j} ψ_i(lectura v) − 1 + g_j (g·v)/|g|². Es una contracción de razón 1/2 en la bola del
  máximo de radio 2Kδ y la deja invariante; su punto fijo anula F (W Y = 1), y g·F(v) = g·v da el
  calibre y el equilibrio.

Se reutilizan `fp_factor` (FisicoPuntos), `lecturaCuatro` (ReinasMascara/Linea), `parMargen`
(ReinasMascara/Par) y el esquema de `fijaCoordenadas` (ReinasMomentos/DiscoFijo), transferido a vectores
reales.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## N2. Raíz pequeña de t(1−t)³ = y -/

/-- t ↦ t(1−t)³ crece estrictamente hasta 1/4: el cociente de diferencias es positivo (`fp_factor`,
que sólo pide x + y < 1/2). -/
theorem fc_crece {x y : ℝ} (hxy : x < y) (hy : y ≤ 1/4) : x * (1 - x)^3 < y * (1 - y)^3 := by
  have hB := fp_factor x y (by linarith)
  have e : y * (1 - y)^3 - x * (1 - x)^3 = (y - x) * (1 - 3*(x+y) + 3*(x^2+x*y+y^2) -
      (x+y)*(x^2+y^2)) := by ring
  have := mul_pos (sub_pos.mpr hxy) hB
  linarith

/-- Lo que da la elección cuando hay raíz en [0, 1/4]. -/
theorem fc_raizEspec {y : ℝ} (h : ∃ t ∈ Set.Icc (0:ℝ) (1/4), t * (1 - t)^3 = y) :
    0 ≤ raizBethe y ∧ raizBethe y ≤ 1/4 ∧ raizBethe y * (1 - raizBethe y)^3 = y := by
  rw [raizBethe, dif_pos h]
  obtain ⟨⟨h0, h1⟩, h2⟩ := h.choose_spec
  exact ⟨h0, h1, h2⟩

/-- Valor intermedio: para 0 ≤ y ≤ 27/256 hay raíz en [0, 1/4]. -/
theorem fc_existe {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 27/256) :
    ∃ t ∈ Set.Icc (0:ℝ) (1/4), t * (1 - t)^3 = y := by
  have hc : ContinuousOn (fun t : ℝ => t * (1 - t)^3) (Set.Icc 0 (1/4)) := by fun_prop
  have hiv := intermediate_value_Icc (show (0:ℝ) ≤ 1/4 by norm_num) hc
  have hy : y ∈ Set.Icc ((fun t : ℝ => t * (1 - t)^3) 0) ((fun t : ℝ => t * (1 - t)^3) (1/4)) := by
    constructor <;> norm_num <;> linarith
  obtain ⟨t, ht, hty⟩ := hiv hy
  exact ⟨t, ht, hty⟩

/-- Unicidad: una raíz en [0, 1/4] es la elegida. -/
theorem fc_unica {y t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/4) (ht : t * (1 - t)^3 = y) :
    raizBethe y = t := by
  obtain ⟨_, u1, hu⟩ := fc_raizEspec ⟨t, ⟨h0, h1⟩, ht⟩
  rcases lt_trichotomy (raizBethe y) t with h | h | h
  · have := fc_crece h h1
    linarith
  · exact h
  · have := fc_crece h u1
    linarith

/-- Para 0 ≤ y ≤ 1/16, y ≤ raíz ≤ 2y: la raíz es < 1/5, porque (1/5)(4/5)³ > 1/16, y (4/5)³ ≥ 1/2. -/
theorem fc_cotas {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/16) : y ≤ raizBethe y ∧ raizBethe y ≤ 2 * y := by
  obtain ⟨u0, u1, hu⟩ := fc_raizEspec (fc_existe h0 (by linarith))
  set u := raizBethe y
  have hp : (1 - u)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hq : 0 ≤ (1 - u)^3 := pow_nonneg (by linarith) 3
  refine ⟨?_, ?_⟩
  · rw [← hu]
    exact mul_le_of_le_one_right u0 hp
  · have hu5 : u < 1/5 := by
      by_contra hc
      push_neg at hc
      rcases hc.lt_or_eq with hc | hc
      · have := fc_crece hc u1
        norm_num at this
        linarith
      · rw [← hc] at hu
        norm_num at hu
        linarith
    have h45 : (4/5 : ℝ)^3 ≤ (1 - u)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [← hu]
    nlinarith

/-- Segundo orden de la exponencial: eˢ − eˢ′ − (s − s′) está entre (eˢ′ − 1)(s − s′) y (eˢ − 1)(s − s′),
y |eˣ − 1| ≤ 2|x| si |x| ≤ 1. -/
theorem fc_expSegundo {s s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    |Real.exp s - Real.exp s' - (s - s')| ≤ 2 * |s - s'| * (|s| + |s'|) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s - s')) (Real.exp_pos s').le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s' - s)) (Real.exp_pos s).le
  rw [← Real.exp_add, show s' + (s - s') = s by ring] at h1
  rw [← Real.exp_add, show s + (s' - s) = s' by ring] at h2
  have hA := Real.abs_exp_sub_one_le hs
  have hB := Real.abs_exp_sub_one_le hs'
  have hu : 0 ≤ |s - s'| := abs_nonneg _
  have k1 : -(|Real.exp s' - 1| * |s - s'|) ≤ (Real.exp s' - 1) * (s - s') := by
    rw [← abs_mul]; exact neg_abs_le _
  have k2 : (Real.exp s - 1) * (s - s') ≤ |Real.exp s - 1| * |s - s'| := by
    rw [← abs_mul]; exact le_abs_self _
  have m1 : |Real.exp s - 1| * |s - s'| ≤ 2 * |s| * |s - s'| := mul_le_mul_of_nonneg_right hA hu
  have m2 : |Real.exp s' - 1| * |s - s'| ≤ 2 * |s'| * |s - s'| := mul_le_mul_of_nonneg_right hB hu
  have p1 : 0 ≤ |Real.exp s - 1| * |s - s'| := mul_nonneg (abs_nonneg _) hu
  have p2 : 0 ≤ |Real.exp s' - 1| * |s - s'| := mul_nonneg (abs_nonneg _) hu
  rw [abs_le]
  constructor <;> nlinarith

/-- Cociente de diferencias de t(1−t)³ (el polinomio de `fp_factor`). -/
def fc_cociente (x z : ℝ) : ℝ := 1 - 3*(x+z) + 3*(x^2+x*z+z^2) - (x+z)*(x^2+z^2)

theorem fc_dif (x z : ℝ) : x * (1 - x)^3 - z * (1 - z)^3 = (x - z) * fc_cociente x z := by
  unfold fc_cociente; ring

/-- Con x + z ≤ 1/5 el cociente es ≥ 1/3, por la descomposición de `fp_factor`. -/
theorem fc_cocienteCota {x z : ℝ} (hs : x + z ≤ 1/5) : 1/3 ≤ fc_cociente x z := by
  have e : fc_cociente x z =
      (1/2)*(1/2 - (x+z))*(2-(x+z))^2 + (1/4)*(x-z)^2*(3-2*(x+z)) := by unfold fc_cociente; ring
  rw [e]
  have h1 : (9/5 : ℝ)^2 ≤ (2 - (x+z))^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 : 0 ≤ (1/4)*(x-z)^2*(3-2*(x+z)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  have h3 : (3/10 : ℝ) * (9/5)^2 ≤ (1/2 - (x+z)) * (2 - (x+z))^2 :=
    mul_le_mul (by linarith) h1 (by norm_num) (by linarith)
  nlinarith

/-- Q(a,b) − Q(t,t) = (a − t)R₁ + (b − t)R₂, con |R₁|, |R₂| ≤ 4 en [0, 1/10]. -/
theorem fc_cocienteDif {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10) (hb : 0 ≤ b) (hb' : b ≤ 1/10)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    |fc_cociente a b - fc_cociente t t| ≤ 4 * |a - t| + 4 * |b - t| := by
  have e : fc_cociente a b - fc_cociente t t =
      (a - t) * (-3 + 3*(a+t) + 3*b - (a^2+a*t+t^2) - b*(a+t) - b^2) +
      (b - t) * (-3 + 3*t + 3*(b+t) - t^2 - t*(b+t) - (b^2+b*t+t^2)) := by
    unfold fc_cociente; ring
  have qa := mul_nonneg ha (sub_nonneg.2 ha')
  have qb := mul_nonneg hb (sub_nonneg.2 hb')
  have qt := mul_nonneg ht (sub_nonneg.2 ht')
  have pat := mul_nonneg ha ht
  have pab := mul_nonneg ha hb
  have pbt := mul_nonneg hb ht
  have pat' := mul_nonneg ha (sub_nonneg.2 ht')
  have pab' := mul_nonneg ha (sub_nonneg.2 hb')
  have pbt' := mul_nonneg hb (sub_nonneg.2 ht')
  have r1 : |-3 + 3*(a+t) + 3*b - (a^2+a*t+t^2) - b*(a+t) - b^2| ≤ 4 := by
    rw [abs_le]; constructor <;> nlinarith
  have r2 : |-3 + 3*t + 3*(b+t) - t^2 - t*(b+t) - (b^2+b*t+t^2)| ≤ 4 := by
    rw [abs_le]; constructor <;> nlinarith
  rw [e]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left r1 (abs_nonneg (a - t))
  have := mul_le_mul_of_nonneg_left r2 (abs_nonneg (b - t))
  linarith

/-- Núcleo del desarrollo de segundo orden, en términos de las raíces a, b y t de y eˢ, y eˢ′ e y:
con D = a − b − (y/Q(t,t))(s − s′), D·Q(a,b)·Q(t,t) = y Q(t,t)(eˢ − eˢ′ − (s − s′)) +
y(s − s′)(Q(t,t) − Q(a,b)), y de ahí |D| ≤ (6y + 216y²)|s − s′|(|s| + |s′|) ≤ 32t|s − s′|(|s| + |s′|). -/
theorem fc_nucleo {a b t y s s' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10) (hb : 0 ≤ b) (hb' : b ≤ 1/10)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10) (hy : 0 < y) (hy' : y ≤ 1/64) (hyt : y ≤ t)
    (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (fa : a * (1 - a)^3 = y * Real.exp s) (fb : b * (1 - b)^3 = y * Real.exp s')
    (ft : t * (1 - t)^3 = y) :
    |a - b - t * (1 - t) / (1 - 4 * t) * (s - s')| ≤ 32 * t * |s - s'| * (|s| + |s'|) := by
  have qab := fc_cocienteCota (x := a) (z := b) (by linarith)
  have qtt := fc_cocienteCota (x := t) (z := t) (by linarith)
  have qat := fc_cocienteCota (x := a) (z := t) (by linarith)
  have qbt := fc_cocienteCota (x := b) (z := t) (by linarith)
  have dab : (a - b) * fc_cociente a b = y * (Real.exp s - Real.exp s') := by
    rw [← fc_dif, fa, fb]; ring
  have dat : (a - t) * fc_cociente a t = y * (Real.exp s - 1) := by
    rw [← fc_dif, fa, ft]; ring
  have dbt : (b - t) * fc_cociente b t = y * (Real.exp s' - 1) := by
    rw [← fc_dif, fb, ft]; ring
  -- respuesta lineal: t(1−t)/(1−4t) = y/Q(t,t)
  have hQ : fc_cociente t t = (1 - t)^2 * (1 - 4*t) := by unfold fc_cociente; ring
  have h4t : 0 < 1 - 4 * t := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hh : t * (1 - t) / (1 - 4 * t) = y / fc_cociente t t := by
    rw [hQ, ← ft]; field_simp; ring
  -- |a − t| ≤ 6y|s| y |b − t| ≤ 6y|s′|
  have cota (x σ : ℝ) (hq : 1/3 ≤ fc_cociente x t) (hσ : |σ| ≤ 1)
      (hd : (x - t) * fc_cociente x t = y * (Real.exp σ - 1)) : |x - t| ≤ 6 * y * |σ| := by
    have e : |x - t| * fc_cociente x t = y * |Real.exp σ - 1| := by
      rw [← abs_of_pos (show 0 < fc_cociente x t by linarith), ← abs_mul, hd, abs_mul,
        abs_of_pos hy]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hσ) hy.le
    have h2 := mul_nonneg (abs_nonneg (x - t)) (sub_nonneg.2 hq)
    nlinarith
  have eat := cota a s qat hs dat
  have ebt := cota b s' qbt hs' dbt
  have edq := fc_cocienteDif ha ha' hb hb' ht ht'
  have hE := fc_expSegundo hs hs'
  set P := |s - s'| * (|s| + |s'|) with hP
  have hP0 : 0 ≤ P := mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  set Qab := fc_cociente a b
  set Qtt := fc_cociente t t
  rw [hh]
  set D := a - b - y / Qtt * (s - s')
  have e1 : y / Qtt * Qtt = y := div_mul_cancel₀ y (by linarith)
  have key : D * (Qab * Qtt) = y * Qtt * (Real.exp s - Real.exp s' - (s - s')) +
      y * (s - s') * (Qtt - Qab) := by
    simp only [D]; linear_combination Qtt * dab - (s - s') * Qab * e1
  -- cota de |D|·Q(a,b)·Q(t,t)
  have k1 : |D| * (Qab * Qtt) ≤ y * Qtt * (2 * P) + y * |s - s'| * (24 * y * (|s| + |s'|)) := by
    have hq : 0 < Qab * Qtt := by positivity
    rw [← abs_of_pos hq, ← abs_mul, key]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos hy, abs_of_pos (show 0 < Qtt by linarith)]
      have : 2 * |s - s'| * (|s| + |s'|) = 2 * P := by rw [hP]; ring
      rw [this] at hE
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos hy]
      have h24 : |Qtt - Qab| ≤ 24 * y * (|s| + |s'|) := by rw [abs_sub_comm]; linarith
      exact mul_le_mul_of_nonneg_left h24 (by positivity)
  have hD0 := abs_nonneg D
  have k2 : |D| * Qtt / 3 ≤ |D| * (Qab * Qtt) := by
    have := mul_le_mul_of_nonneg_left qab (mul_nonneg hD0 (show 0 ≤ Qtt by linarith))
    linarith
  have k3 : |D| * Qtt ≤ (6 * y + 216 * y ^ 2) * P * Qtt := by
    have e2 : y * |s - s'| * (24 * y * (|s| + |s'|)) = 24 * y^2 * P := by rw [hP]; ring
    have h3 : 72 * y^2 * P ≤ 216 * y^2 * P * Qtt := by
      have := mul_le_mul_of_nonneg_left qtt (show 0 ≤ 216 * y^2 * P by positivity)
      linarith
    have e3 : (6 * y + 216 * y ^ 2) * P * Qtt = 6 * (y * Qtt * P) + 216 * y^2 * P * Qtt := by ring
    have e4 : y * Qtt * (2 * P) = 2 * (y * Qtt * P) := by ring
    rw [e2, e4] at k1
    rw [e3]
    linarith
  have k4 : |D| ≤ (6 * y + 216 * y ^ 2) * P :=
    le_of_mul_le_mul_right (by linarith) (show 0 < Qtt by linarith)
  have k5 : (6 * y + 216 * y ^ 2) ≤ 32 * t := by
    have h := mul_nonneg hy.le (sub_nonneg.2 hy')
    nlinarith only [h, hyt, hy]
  calc |D| ≤ (6 * y + 216 * y ^ 2) * P := k4
    _ ≤ 32 * t * P := mul_le_mul_of_nonneg_right k5 hP0
    _ = 32 * t * |s - s'| * (|s| + |s'|) := by rw [hP]; ring

/-- Parte de segundo orden de N2: y eˢ ≤ e/64 < 1/16, así que las tres raíces caen en [0, 1/10]. -/
theorem fc_segundo {y s s' : ℝ} (hy : 0 < y) (hy' : y ≤ 1/64) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    |raizBethe (y * Real.exp s) - raizBethe (y * Real.exp s') -
        raizBethe y * (1 - raizBethe y) / (1 - 4 * raizBethe y) * (s - s')| ≤
      32 * raizBethe y * |s - s'| * (|s| + |s'|) := by
  have he (σ : ℝ) (hσ : |σ| ≤ 1) : 0 ≤ raizBethe (y * Real.exp σ) ∧
      raizBethe (y * Real.exp σ) ≤ 1/10 ∧
      raizBethe (y * Real.exp σ) * (1 - raizBethe (y * Real.exp σ))^3 = y * Real.exp σ := by
    have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hσ).2
    have h2 := Real.exp_one_lt_d9
    have hpos : 0 < y * Real.exp σ := mul_pos hy (Real.exp_pos σ)
    have hle : y * Real.exp σ ≤ (1/64) * 2.7182818286 :=
      mul_le_mul hy' (by linarith) (Real.exp_pos σ).le (by norm_num)
    have h16 : y * Real.exp σ ≤ 1/16 := by linarith
    obtain ⟨_, c2⟩ := fc_cotas hpos.le h16
    obtain ⟨c0, _, c3⟩ := fc_raizEspec (fc_existe hpos.le (by linarith))
    exact ⟨c0, by linarith, c3⟩
  obtain ⟨a0, a1, fa⟩ := he s hs
  obtain ⟨b0, b1, fb⟩ := he s' hs'
  obtain ⟨t0, t1⟩ := fc_cotas hy.le (by linarith)
  obtain ⟨_, _, ft⟩ := fc_raizEspec (fc_existe hy.le (by linarith))
  exact fc_nucleo a0 a1 b0 b1 (by linarith) (by linarith) hy hy' t0 hs hs' fa fb ft

/-- N2. Raíz pequeña de t(1−t)³ = y: existencia, unicidad, y ≤ t ≤ 2y y segundo orden. -/
theorem leyRaizBethe : LeyRaizBethe :=
  ⟨fun _ h0 h1 => fc_raizEspec (fc_existe h0 h1), fun _ _ h0 h1 ht => fc_unica h0 h1 ht,
    fun _ h0 h1 => fc_cotas h0 h1, fun _ _ _ hy hy' hs hs' => fc_segundo hy hy' hs hs'⟩

/-! ## N3. Funciones de enlace -/

/-- N3. Las funciones de enlace de una máscara cumplen la hipótesis de segundo orden de N4 con su
respuesta lineal: en las casillas por N2 y t ≤ t(1−t)/(1−4t); en las vacantes por `fc_expSegundo`. -/
theorem enlaceMascara : LeyEnlaceMascara := by
  intro n L y hy _ hy64 a σ σ' hσ hσ'
  simp only [enlace, respuestaMasa]
  by_cases h4 : (inc n L a).card = 4
  · simp only [if_pos h4, Real.exp_zero, mul_one]
    have h := fc_segundo (hy a) (hy64 a h4) hσ hσ'
    have hy1 := hy64 a h4
    obtain ⟨t0, t1⟩ := fc_cotas (hy a).le (by linarith)
    have hpos : 0 < 1 - 4 * raizBethe (y a) := by linarith
    have hle : raizBethe (y a) ≤
        raizBethe (y a) * (1 - raizBethe (y a)) / (1 - 4 * raizBethe (y a)) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    refine h.trans ?_
    have hP : 0 ≤ |σ - σ'| * (|σ| + |σ'|) :=
      mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have := mul_le_mul_of_nonneg_right hle hP
    nlinarith
  · simp only [if_neg h4, Real.exp_zero, mul_one]
    have h := fc_expSegundo hσ hσ'
    have e : y a * Real.exp σ - y a * Real.exp σ' - y a * (σ - σ') =
        y a * (Real.exp σ - Real.exp σ' - (σ - σ')) := by ring
    rw [e, abs_mul, abs_of_pos (hy a)]
    have hP : 0 ≤ |σ - σ'| * (|σ| + |σ'|) :=
      mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left h (hy a).le
    nlinarith [hy a]

/-! ## N4. Contracción de Newton en norma del máximo -/

/-- Punto fijo en la bola del máximo: transferencia de `fijaCoordenadas` (ReinasMomentos/DiscoFijo), de
`Indice n → ℂ` a vectores reales sobre un índice cualquiera y con radio R ≥ 0; sólo la existencia. -/
theorem fc_puntoFijo {ι : Type*} {R : ℝ} (hR : 0 ≤ R) {f : (ι → ℝ) → (ι → ℝ)}
    (hB : ∀ z, (∀ i, |z i| ≤ R) → ∀ i, |f z i| ≤ R)
    (hC : ∀ z w, (∀ i, |z i| ≤ R) → (∀ i, |w i| ≤ R) →
      ∀ d : ℝ, 0 ≤ d → (∀ i, |z i - w i| ≤ d) → ∀ i, |f z i - f w i| ≤ d / 2) :
    ∃ z, (∀ i, |z i| ≤ R) ∧ f z = z := by
  let X (k : ℕ) := f^[k] 0
  let e (k : ℕ) := R * ((1/2 : ℝ)^k)
  have he (k : ℕ) : 0 ≤ e k := by unfold e; positivity
  have e₀ : Filter.Tendsto e Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [mul_zero] using h.const_mul R
  have Xs (k) : X (k+1) = f (X k) := Function.iterate_succ_apply' f k 0
  have bs (k) : ∀ i, |X k i| ≤ R := by
    induction k with
    | zero => intro i; simp [X, hR]
    | succ k ih => rw [Xs]; exact hB _ ih
  have hdist (k m : ℕ) (hm : k ≤ m) (i) : |X m i - X k i| ≤ e k := by
    induction k generalizing m i with
    | zero =>
      simpa only [X, Function.iterate_zero_apply, Pi.zero_apply, sub_zero, e, pow_zero, mul_one]
        using bs m i
    | succ k ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [Xs m, Xs k]
        exact (hC _ _ (bs m) (bs k) _ (he k) (ih m (by omega)) i).trans_eq
          (by unfold e; rw [pow_succ]; ring)
  have lim (i : ι) : ∃ z, Filter.Tendsto (fun k => X k i) Filter.atTop (nhds z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨k, hk⟩ := (e₀.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact (hdist k m hm i).trans_lt hk
  choose z hz using lim
  have bz : ∀ i, |z i| ≤ R := fun i => le_of_tendsto (hz i).abs
    (Filter.Eventually.of_forall fun k => bs k i)
  have d (k : ℕ) (i) : |z i - X k i| ≤ e k :=
    le_of_tendsto ((hz i).sub tendsto_const_nhds).abs
      ((Filter.eventually_ge_atTop k).mono fun m hm => hdist k m hm i)
  have fix (i : ι) : f z i = z i := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    have h := e₀.div_const 2
    rw [zero_div] at h
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub ((hz i).comp (Filter.tendsto_add_atTop_nat 1))).abs h
      (Filter.Eventually.of_forall fun k => ?_)
    change |f z i - X (k+1) i| ≤ e k / 2
    rw [Xs]
    exact hC _ _ bz (bs k) _ (he k) (d k) i
  exact ⟨z, bz, funext fix⟩

/-- Cota por filas: |(Y x)_j| ≤ K·M si las filas de Y suman ≤ K en valor absoluto y |x| ≤ M (la cuenta de
`contraccionFila`, por filas en lugar de columnas). -/
theorem fc_filas {r : ℕ} {Y : Matrix (Fin r) (Fin r) ℝ} {K M : ℝ} (hY : ReinasGanancia.Filas Y K)
    (hM : 0 ≤ M) {x : Fin r → ℝ} (hx : ∀ k, |x k| ≤ M) (j : Fin r) :
    |Matrix.mulVec Y x j| ≤ K * M := by
  calc |Matrix.mulVec Y x j| = |∑ k, Y j k * x k| := rfl
    _ ≤ ∑ k, |Y j k * x k| := abs_sum_le_sum_abs _ _
    _ = ∑ k, |Y j k| * |x k| := by simp only [abs_mul]
    _ ≤ ∑ k, |Y j k| * M := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
    _ = (∑ k, |Y j k|) * M := (sum_mul _ _ _).symm
    _ ≤ K * M := mul_le_mul_of_nonneg_right (hY j) hM

/-- La lectura es lineal en el campo. -/
theorem fc_lecturaSub {r s : ℕ} (a : Fin s → Finset (Fin r)) (v w : Fin r → ℝ) (i : Fin s) :
    ReinasMascara.lectura a (v - w) i =
      ReinasMascara.lectura a v i - ReinasMascara.lectura a w i := by
  simp only [ReinasMascara.lectura, Pi.sub_apply, sum_sub_distrib]

/-- Fila j de la jacobiana con la dirección nula repuesta (como `hfila` en la prueba de `rayleigh`,
con `parMargen`): Σ_k W_jk x_k = Σ_{i ∋ j} d_i lectura(x)_i + g_j (g·x)/|g|². -/
theorem fc_fila {r s : ℕ} (a : Fin s → Finset (Fin r)) (d : Fin s → ℝ) (g x : Fin r → ℝ)
    (j : Fin r) :
    Matrix.mulVec (Matrix.of (corregida a d g)) x j =
      (∑ i ∈ univ.filter (fun i => j ∈ a i), d i * ReinasMascara.lectura a x i) +
        g j * (∑ k, g k * x k) / (∑ k, g k ^ 2) := by
  have hcruce (k : Fin r) : cruce a univ d j k = margen a (univ.filter (fun i => j ∈ a i)) d k := by
    rw [cruce, margen, filter_filter]
  have h1 : (∑ k, cruce a univ d j k * x k) =
      ∑ i ∈ univ.filter (fun i => j ∈ a i), d i * ReinasMascara.lectura a x i := by
    simp_rw [hcruce]
    exact (parMargen (a := a) (I := univ.filter (fun i => j ∈ a i)) (J := univ)
      (fun i _ => subset_univ (a i)) d x).symm
  have h2 : (∑ k, g j * g k / (∑ k, g k ^ 2) * x k) =
      g j * (∑ k, g k * x k) / (∑ k, g k ^ 2) := by
    rw [mul_sum, sum_div]; refine sum_congr rfl fun k _ => ?_; ring
  rw [← h1, ← h2, ← sum_add_distrib]
  show (∑ k, Matrix.of (corregida a d g) j k * x k) = _
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply, corregida]
  ring

/-- N4. Contracción de Newton en norma del máximo para los márgenes con funciones de enlace. -/
theorem contraccionMascara : LeyContraccionMascara := by
  intro r s a ψ d g Y K Λ δ hcard hnula hsum hg hd hd2 hK hΛ hδ hψ hY hYK hres h256 h8
  set R : ℝ := 2 * K * δ with hRdef
  have hR : 0 ≤ R := by positivity
  have h4R : 4 * R ≤ 1 := by rw [hRdef]; linarith
  set W : Matrix (Fin r) (Fin r) ℝ := Matrix.of (corregida a d g) with hW
  -- residuo de los márgenes con la dirección nula repuesta
  set F : (Fin r → ℝ) → (Fin r → ℝ) := fun v j =>
    (∑ i ∈ univ.filter (fun i => j ∈ a i), ψ i (ReinasMascara.lectura a v i)) - 1 +
      g j * (∑ k, g k * v k) / (∑ k, g k ^ 2) with hF
  -- paso de Newton con la inversa Y
  set T : (Fin r → ℝ) → (Fin r → ℝ) := fun v => v - Matrix.mulVec Y (F v) with hT
  -- resto de segundo orden en la bola: |W(v − w) − (F v − F w)| ≤ 64ΛRD
  have hresto : ∀ v w, (∀ k, |v k| ≤ R) → (∀ k, |w k| ≤ R) → ∀ D, 0 ≤ D →
      (∀ k, |v k - w k| ≤ D) →
      ∀ j, |Matrix.mulVec W (v - w) j - (F v j - F w j)| ≤ 64 * Λ * R * D := by
    intro v w hv hw D hD hvw j
    set S := univ.filter (fun i => j ∈ a i)
    have e1 : (∑ i ∈ S, d i * ReinasMascara.lectura a (v - w) i) =
        ∑ i ∈ S, d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i) := by
      simp only [fc_lecturaSub]
    have e2 : (∑ k, g k * (v - w) k) = (∑ k, g k * v k) - ∑ k, g k * w k := by
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    have e3 : (∑ i ∈ S, (ψ i (ReinasMascara.lectura a v i) - ψ i (ReinasMascara.lectura a w i) -
        d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i))) =
        (∑ i ∈ S, ψ i (ReinasMascara.lectura a v i)) -
          (∑ i ∈ S, ψ i (ReinasMascara.lectura a w i)) -
          ∑ i ∈ S, d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i) := by
      rw [sum_sub_distrib, sum_sub_distrib]
    have e : Matrix.mulVec W (v - w) j - (F v j - F w j) =
        -∑ i ∈ S, (ψ i (ReinasMascara.lectura a v i) - ψ i (ReinasMascara.lectura a w i) -
          d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i)) := by
      rw [hW, fc_fila, e1, e2, e3]
      simp only [F]
      ring
    have hX : ∀ i, |ψ i (ReinasMascara.lectura a v i) - ψ i (ReinasMascara.lectura a w i) -
        d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i)| ≤
        32 * Λ * R * D * d i := by
      intro i
      have h1 : |ReinasMascara.lectura a v i| ≤ 4 * R :=
        lecturaCuatro hR (hcard i) (fun k _ => hv k)
      have h2 : |ReinasMascara.lectura a w i| ≤ 4 * R :=
        lecturaCuatro hR (hcard i) (fun k _ => hw k)
      have h3 : |ReinasMascara.lectura a v i - ReinasMascara.lectura a w i| ≤ 4 * D := by
        rw [← fc_lecturaSub]
        exact lecturaCuatro hD (hcard i) (fun k _ => by simpa only [Pi.sub_apply] using hvw k)
      refine (hψ i _ _ (h1.trans h4R) (h2.trans h4R)).trans ?_
      have hΛd : 0 ≤ Λ * d i := mul_nonneg hΛ (hd i)
      calc Λ * d i * |ReinasMascara.lectura a v i - ReinasMascara.lectura a w i| *
            (|ReinasMascara.lectura a v i| + |ReinasMascara.lectura a w i|) ≤
            Λ * d i * (4 * D) * (8 * R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hΛd) (by linarith) (by positivity)
            (by positivity)
        _ = 32 * Λ * R * D * d i := by ring
    rw [e, abs_neg]
    calc |∑ i ∈ S, (ψ i (ReinasMascara.lectura a v i) - ψ i (ReinasMascara.lectura a w i) -
          d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i))|
        ≤ ∑ i ∈ S, |ψ i (ReinasMascara.lectura a v i) - ψ i (ReinasMascara.lectura a w i) -
          d i * (ReinasMascara.lectura a v i - ReinasMascara.lectura a w i)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, 32 * Λ * R * D * d i := sum_le_sum fun i _ => hX i
      _ = 32 * Λ * R * D * ∑ i ∈ S, d i := (mul_sum _ _ _).symm
      _ ≤ 32 * Λ * R * D * 2 := mul_le_mul_of_nonneg_left (hd2 j) (by positivity)
      _ = 64 * Λ * R * D := by ring
  -- contracción de razón 1/2 en la bola: T v − T w = Y (W(v − w) − (F v − F w))
  have hC : ∀ v w, (∀ k, |v k| ≤ R) → (∀ k, |w k| ≤ R) → ∀ D, 0 ≤ D →
      (∀ k, |v k - w k| ≤ D) → ∀ j, |T v j - T w j| ≤ D / 2 := by
    intro v w hv hw D hD hvw j
    have hdif : T v - T w = Matrix.mulVec Y (Matrix.mulVec W (v - w) - (F v - F w)) := by
      simp only [T, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hY, Matrix.one_mulVec]
      abel
    have h := fc_filas hYK (by positivity : 0 ≤ 64 * Λ * R * D) (hresto v w hv hw D hD hvw) j
    rw [show T v j - T w j = (T v - T w) j from rfl, hdif]
    calc _ ≤ K * (64 * Λ * R * D) := h
      _ = (256 * K^2 * Λ * δ) * (D / 2) := by rw [hRdef]; ring
      _ ≤ 1 * (D / 2) := mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = D / 2 := one_mul _
  -- la bola de radio R = 2Kδ es invariante: |T 0| ≤ Kδ por el residuo inicial
  have hB : ∀ v, (∀ k, |v k| ≤ R) → ∀ j, |T v j| ≤ R := by
    intro v hv j
    have h0 : ∀ k, |(0 : Fin r → ℝ) k| ≤ R := fun k => by simp [hR]
    have h1 := hC v 0 hv h0 R hR (fun k => by simpa using hv k) j
    have hF0 : ∀ k, |F 0 k| ≤ δ := by
      intro k
      have hl : ∀ i, ReinasMascara.lectura a 0 i = 0 := fun i => by simp [ReinasMascara.lectura]
      simp only [F, hl, Pi.zero_apply, mul_zero, sum_const_zero, zero_div, add_zero]
      exact hres k
    have h2 := fc_filas hYK hδ hF0 j
    have hT0 : T 0 j = -(Matrix.mulVec Y (F 0) j) := by simp [T]
    calc |T v j| = |(T v j - T 0 j) + T 0 j| := by ring_nf
      _ ≤ |T v j - T 0 j| + |T 0 j| := abs_add _ _
      _ ≤ R / 2 + K * δ := add_le_add h1 (by rw [hT0, abs_neg]; exact h2)
      _ = R := by rw [hRdef]; ring
  obtain ⟨v, hv, hfix⟩ := fc_puntoFijo hR hB hC
  -- en el punto fijo Y F(v) = 0, y como W Y = 1, F(v) = 0
  have hYF : Matrix.mulVec Y (F v) = 0 := by
    have h : v - Matrix.mulVec Y (F v) = v := hfix
    exact sub_eq_self.mp h
  have hWY : W * Y = 1 := Matrix.mul_eq_one_comm.mp hY
  have hFv : F v = 0 := by
    have h := congrArg (Matrix.mulVec W) hYF
    rwa [Matrix.mulVec_mulVec, hWY, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  -- calibre: 0 = g·F(v) = Σ_i ψ_i · lectura(g)_i − Σ g + g·v = g·v
  have hgv : ∑ k, g k * v k = 0 := by
    have hsumF : ∑ j, g j * F v j = 0 := by simp [hFv]
    have hpar := parMargen (a := a) (I := univ) (J := univ) (fun i _ => subset_univ (a i))
      (fun i => ψ i (ReinasMascara.lectura a v i)) g
    have hl0 : (∑ i, ψ i (ReinasMascara.lectura a v i) * ReinasMascara.lectura a g i) = 0 := by
      simp [hnula]
    have hm : (∑ j, margen a univ (fun i => ψ i (ReinasMascara.lectura a v i)) j * g j) = 0 := by
      rw [← hpar, hl0]
    have e : ∑ j, g j * F v j =
        (∑ j, margen a univ (fun i => ψ i (ReinasMascara.lectura a v i)) j * g j) -
          (∑ j, g j) + (∑ k, g k * v k) := by
      have h3 : ∀ j, g j * F v j =
          margen a univ (fun i => ψ i (ReinasMascara.lectura a v i)) j * g j -
            g j + g j ^ 2 * ((∑ k, g k * v k) / (∑ k, g k ^ 2)) := by
        intro j; simp only [F, margen]; ring
      rw [sum_congr rfl fun j _ => h3 j, sum_add_distrib, sum_sub_distrib, ← sum_mul,
        mul_div_cancel₀ _ hg]
    rw [e, hm, hsum] at hsumF
    linarith
  refine ⟨v, ⟨fun j hj => absurd (mem_univ j) hj, by simpa using hgv⟩, fun j => hv j, ?_⟩
  intro j _
  have h := congrFun hFv j
  simp only [F, hgv, mul_zero, zero_div, add_zero, Pi.zero_apply] at h
  linarith

end
end ReinasFila.Fisico
