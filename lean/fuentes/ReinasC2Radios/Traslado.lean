import ReinasC2Campo
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Una reserva común para las derivadas y los coeficientes en las caras.
La longitud del traslado es independiente del grado de activación. -/
namespace ReinasC2Radios.Traslado
open ReinasC2Campo ReinasC2Paso ReinasCierreDos ReinasUnion.Norma
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasExtraccion (ejesLibres)
open ReinasInserta (diferenciaActiva)
open Finset Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 3200

variable {s d l j : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {R C K ζ χ δ q a : ℝ} {μ : Campo.Vector s}

/-- Se pasa al límite en cada diferencia finita, incluso si la serie
sólo se sabe convergente en los subconjuntos de la máscara. -/
theorem precioLimite {f : ℕ → Campo.Escalar s} {w : ℕ → ℝ}
    (hf : ∀ j, precio A Prod.fst d (f j) ≤ w j)
    (hw : HasSum w C) :
    (∀ Y ⊆ A, Summable (fun j => f j Y)) ∧
    precio A Prod.fst d (fun Y => ∑' j, f j Y) ≤ C := by
  have hs (Y) (hY : Y ⊆ A) : Summable (fun j => f j Y) := by
    apply Summable.of_norm_bounded w hw.summable
    intro j
    rw [Real.norm_eq_abs]
    exact (evalua A Prod.fst d (f j) hY).trans (hf j)
  refine ⟨hs,?_⟩
  let g (n : ℕ) (Y : Finset (Sitio s)) := ∑ j ∈ range n, f j Y
  have hd (I : Finset (Sitio s)) (hi : I ⊆ A) :
      Tendsto (fun n => diferenciaActiva (g n) I) atTop
        (𝓝 (diferenciaActiva (fun Y => ∑' j, f j Y) I)) := by
    unfold diferenciaActiva
    exact tendsto_finset_sum _ fun Y hY =>
      ((hs Y ((mem_powerset.mp hY).trans hi)).hasSum.tendsto_sum_nat).const_mul _
  have ht : Tendsto (fun n => precio A Prod.fst d (g n)) atTop
      (𝓝 (precio A Prod.fst d (fun Y => ∑' j, f j Y))) := by
    unfold precio
    exact tendsto_finset_sum _ fun I hI => (hd I (mem_powerset.mp hI)).abs.const_mul _
  refine le_of_tendsto_of_tendsto ht hw.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  exact (Centrado.lineal A Prod.fst d (range n) f).trans (sum_le_sum fun i _ => hf i)

abbrev Origen (s : ℕ) := (r : ℕ) → (Fin r → Sitio s) → ℝ

def Acota (u : Origen s) (C R : ℝ) : Prop :=
  ∀ r, 2 ≤ r → ∀ i, |u r i| ≤ C*s*(R/s)^r

def termino (u : Origen s) (μ : Campo.Vector s) (l : ℕ)
    (i : Fin l → Sitio s) (j : ℕ) (Y : Finset (Sitio s)) : ℝ :=
  ((l+j).choose j : ℝ) * ∑ k : Fin j → Sitio s,
    u (l+j) (Fin.append i k) * ∏ t, μ (k t) Y

def b (u : Origen s) (μ : Campo.Vector s) : Palabra.Coef (Sitio s) (Sitio s) :=
  fun l i Y => if 2 ≤ l then ∑' j, termino u μ l i j Y else 0

def H (u : Origen s) : Gradiente.Hess s :=
  fun μ i j Y => 2*b u μ 2 ![i,j] Y

variable {u : Origen s}

theorem masividad (j : ℕ) :
    (∑ k : Fin j → Sitio s, ∏ t, precio A Prod.fst d (μ (k t))) =
      Campo.volumen A d μ ^ j := by
  rw [← Fintype.prod_sum (κ:=fun _ : Fin j => Sitio s)
    (fun _ i => precio A Prod.fst d (μ i))]
  simp [Campo.volumen]

theorem porTermino (hu : Acota u C R) (hl : 2 ≤ l) (i : Fin l → Sitio s) (j : ℕ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    precio A Prod.fst d (termino u μ l i j) ≤
      C*s*(2*(R/s))^l * (2*(R/s)*Campo.volumen A d μ)^j := by
  have hv : 0 ≤ Campo.volumen A d μ := sum_nonneg fun _ _ => pago _ _ _ _
  have hch : ((l+j).choose j : ℝ) ≤ 2^(l+j) := by
    exact_mod_cast (Nat.choose_le_two_pow (l+j) j (by omega)).le
  unfold termino
  rw [Derivada.homogenea,abs_of_nonneg (by positivity : 0 ≤ ((l+j).choose j : ℝ))]
  refine (mul_le_mul hch (Centrado.lineal A Prod.fst d univ
    (fun k Y => u (l+j) (Fin.append i k) * ∏ t, μ (k t) Y)) (pago _ _ _ _) (by positivity)).trans ?_
  have he : C*s*(2*(R/s))^l * (2*(R/s)*Campo.volumen A d μ)^j =
      2^(l+j)*(C*s*(R/s)^(l+j)*(Campo.volumen A d μ)^j) := by
    rw [pow_add,pow_add,mul_pow,mul_pow,mul_pow]
    ring
  rw [he,← masividad]
  conv_rhs => arg 2; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
  rw [Derivada.homogenea]
  exact mul_le_mul (hu _ (by omega) _)
    (Media.acumulado A Prod.fst d (fun t => μ (k t)) univ)
    (pago _ _ _ _) (by positivity)

theorem reduce (hu : Acota u C R) (hl : 2 ≤ l) (i : Fin l → Sitio s)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : R/s*Campo.volumen A d μ ≤ 1/4) :
    (∀ Y ⊆ A, Summable (fun j => termino u μ l i j Y)) ∧
    precio A Prod.fst d (b u μ l i) ≤ 2*C*s*(2*(R/s))^l := by
  have hv : 0 ≤ Campo.volumen A d μ := sum_nonneg fun _ _ => pago _ _ _ _
  have hh : 2*(R/s)*Campo.volumen A d μ ≤ 1/2 := by linarith
  have hw := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 2*(R/s)*Campo.volumen A d μ)
    (hh.trans_lt (by norm_num))).mul_left (C*s*(2*(R/s))^l)
  obtain ⟨ht,hb⟩ := precioLimite (f:=termino u μ l i) (A:=A) (d:=d)
    (fun j => porTermino hu hl i j hC hR) hw
  refine ⟨ht,?_⟩
  rw [show b u μ l i = fun Y => ∑' j, termino u μ l i j Y by funext Y; simp only [b,hl,if_true]]
  refine hb.trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-2*(R/s)*Campo.volumen A d μ)]
  exact (show C*s*(2*(R/s))^l = 2*C*s*(2*(R/s))^l*(1/2) by ring).le.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


theorem dos (hu : Acota u C R) (hs : 0 < s)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : R/s*Campo.volumen A d μ ≤ 1/4)
    (hk : 16*C*R^2 ≤ K) (i : Fin 2 → Sitio s) :
    2*precio A Prod.fst d (b u μ 2 i) ≤ K / s := by
  have hs' : 0 < (s:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (reduce hu le_rfl i hC hR hμ).2 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ = 16*C*R^2/s := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right hk hs'.le

theorem todos (hu : Acota u C R) (hs : 0 < s)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : R/s*Campo.volumen A d μ ≤ 1/4)
    (hk : 16*C*R^2 ≤ K) (h' : 2*R ≤ K) :
    Palabra.Acota A Prod.fst d (b u μ) (Mayor.peso K s) := by
  have hk' : 0 ≤ K := (show 0 ≤ 2*R by positivity).trans h'
  constructor
  · intro l
    change 0 ≤ Mayor.peso K s l
    unfold Mayor.peso
    split <;> positivity
  intro l i
  by_cases hl : 2 ≤ l
  · refine (reduce hu hl i hC hR hμ).2.trans ?_
    rw [Mayor.peso,if_pos hl]
    calc
      _ = (8*C*R^2/s)*(2*R/s)^(l-2) := by
        rw [show 2*(R/s)=2*R/s by ring]
        conv_lhs => rw [show l = 2+(l-2) by omega, pow_add]
        field_simp
        ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ C*R^2 by positivity]) (by positivity))
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h' (by positivity)) _)
        (by positivity) (by positivity)
  · rw [show b u μ l i = fun _ => 0 by funext Y; simp [b,hl],Centrado.cte,Mayor.peso,if_neg hl,abs_zero]

theorem hess (hu : Acota u C R) (hs : 0 < s)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : R/s*Campo.volumen A d μ ≤ 1/4)
    (hk : 16*C*R^2 ≤ K) (i j : Sitio s) :
    precio A Prod.fst d (H u μ i j) ≤ K/s := by
  unfold H
  rw [Derivada.homogenea,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact dos hu hs hC hR hμ hk _


open Metric ReinasFisica.Coordenadas

/-- Eliminamos el sumando aditivo de la cota de Cauchy por normalización. -/
theorem cauchyLineal {f : E s → ℂ} {r N : ℝ} {x : E s} (hr : 0 < r) (hn : 0 < N)
    (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ y ∈ ball (0:E s) R, ‖f y‖ ≤ N) (hx : ‖x‖+r ≤ R) :
    ‖fderiv ℂ f x‖ ≤ (3/r)*N := by
  have he : x ∈ ball (0:E s) R := mem_ball_zero_iff.mpr (by linarith)
  have hs : ‖((N:ℂ)⁻¹)‖ = N⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  have hd : AnalyticOnNhd ℂ (fun y => (N:ℂ)⁻¹ • f y) (ball 0 R) :=
    fun y hy => (ha y hy).fun_const_smul
  have ht (y : E s) (hy : y ∈ ball 0 R) : ‖(N:ℂ)⁻¹ • f y‖ ≤ 1 := by
    rw [norm_smul,hs,← div_eq_inv_mul,div_le_iff₀ hn,one_mul]
    exact hb y hy
  have h := Potencial.cauchy hr (by norm_num : 0 ≤ (1:ℝ)) hd ht hx
  rw [fderiv_const_smul (ha x he).differentiableAt] at h
  refine ContinuousLinearMap.opNorm_le_bound' _ (by positivity) ?_
  intro v _
  have hv := (((N:ℂ)⁻¹ • fderiv ℂ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.smul_apply,norm_smul,hs,← div_eq_inv_mul,div_le_iff₀ hn] at hv
  exact hv.trans_eq (by ring)

def jet (f : E s → ℂ) : (r : ℕ) → (Fin r → Sitio s) → E s → ℂ
  | 0, _ => f
  | r+1, i => fun z => fderiv ℂ (jet f r (Fin.tail i)) z (borra {i 0})

theorem analitico {f : E s → ℂ} (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (l : ℕ) (i : Fin l → Sitio s) : AnalyticOnNhd ℂ (jet f l i) (ball 0 R) := by
  induction l with
  | zero => exact ha
  | succ l ih =>
    intro z hz
    let ev := ContinuousLinearMap.apply ℂ ℂ (borra {i 0})
    exact (ev.analyticAt _).comp ((ih (Fin.tail i) z hz).fderiv)

theorem cotaJet {f : E s → ℂ} {r N : ℝ} (hr : 0 < r) (hn : 0 < N)
    (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ y ∈ ball (0:E s) R, ‖f y‖ ≤ N)
    (l : ℕ) (i : Fin l → Sitio s) (z : E s) (hz : ‖z‖+l*r < R) :
    ‖jet f l i z‖ ≤ N*(3/r)^l := by
  induction l generalizing z with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hz
    simpa [jet] using hb z (mem_ball_zero_iff.mpr hz)
  | succ l ih =>
    push_cast at hz
    let X := R-l*r
    have hsub : ball (0:E s) X ⊆ ball 0 R :=
      ball_subset_ball (sub_le_self _ (by positivity))
    have h₁ : AnalyticOnNhd ℂ (jet f l (Fin.tail i)) (ball 0 X) :=
      fun z h => analitico ha l _ z (hsub h)
    have h₂ (x : E s) (h : x ∈ ball 0 X) :
        ‖jet f l (Fin.tail i) x‖ ≤ N*(3/r)^l :=
      ih _ _ (lt_sub_iff_add_lt.mp (mem_ball_zero_iff.mp h))
    have h₃ := cauchyLineal (x:=z) hr (by positivity : 0 < N*(3/r)^l) h₁ h₂
      (by dsimp [X]; linarith)
    have ht : ‖borra {i 0}‖ ≤ 1 := by simpa using tam ({i 0} : Finset (Sitio s))
    rw [jet]
    refine ((fderiv ℂ (jet f l (Fin.tail i)) z).le_opNorm _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans (h₃.trans_eq (by ring))


variable (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)

def analitica : Origen s :=
  fun r i => (jet (baseCarta P) r i 0).re / r.factorial

theorem cotaAnalitica (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ) :
    Acota (analitica P) (3*χ) (18/ζ) := by
  intro r hr i
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  let t := ζ*s/(2*r)
  have ht : 0 < t := by unfold t; positivity
  have h0 : ‖(0:E s)‖ + r*t < ζ*s := by
    rw [norm_zero,zero_add]
    unfold t
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 2*(r:ℝ))]
    linarith only [show 0 < ζ*s*(r:ℝ) by positivity]
  have hn : 0 < (3*χ)*s := by positivity
  have hj := cotaJet ht hn (baseAnalitica P) (fun y hy => baseAcotada P hs hb.le hy) r i 0 h0
  have he : (r:ℝ)^r / r.factorial ≤ 3^r := by
    refine (Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r).trans ?_
    rw [← mul_one (r:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  rw [analitica,abs_div,abs_of_nonneg (by positivity : 0 ≤ (r.factorial:ℝ))]
  refine (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hj) (by positivity)).trans ?_
  have ht' : 3/t = 6/ζ/s*r := by unfold t; field_simp; ring
  rw [ht',mul_pow,← mul_assoc (3*χ*s), mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [mul_assoc,← mul_pow, show 6/ζ/s * 3 = 18/ζ/s by ring]


def factorial (s : ℕ) : Origen s := fun r i =>
  let U := univ.image i
  if U.card = r ∧ 8*r ≤ s then
    diferenciaActiva (ReinasRetorno.Menores.ajuste s) U / r.factorial
  else 0

theorem cotaFactorial (hs : 0 < s) (hR : 1 ≤ R) (hr : ReinasTerna.Borrado.radio 4 ≤ R) :
    Acota (factorial s) 4 R := by
  intro r h i
  let U := univ.image i
  have hr' : 0 < R := zero_lt_one.trans_le hR
  change |if U.card = r ∧ 8*r ≤ s then _ else (0:ℝ)| ≤ _
  by_cases h₁ : U.card = r ∧ 8*r ≤ s
  · rw [if_pos h₁,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ r.factorial)]
    have hb := Potencial.coeficiente (s:=s) (U:=U) (by rw [h₁.1];exact h₁.2) hR hr
    rw [h₁.1] at hb
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
    have he : (R/(s:ℝ))^r = (R/s)^(r-1)*(R/s) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [he]
    calc
      _ = 4 * (R/(s:ℝ))^(r-1) * 1 := by field_simp; ring
      _ ≤ 4 * (R/(s:ℝ))^(r-1) * R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by field_simp; ring
  · rw [if_neg h₁,abs_zero]
    positivity

def origen : Origen s := fun r i => analitica P r i + factorial s r i

theorem origenPrecio (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ)
    (hR : 1 ≤ R) (hr : ReinasTerna.Borrado.radio 4 ≤ R) (ha : 18/ζ ≤ R) :
    Acota (origen P) (3*χ+4) R := by
  intro r h i
  refine (abs_add_le _ _).trans ?_
  have h₁ := cotaAnalitica P hs hz hb _ h i
  have h₂ := cotaFactorial hs hR hr _ h i
  rw [add_mul,add_mul]
  refine add_le_add (h₁.trans ?_) h₂
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by positivity)) _)
    (by positivity)


/-- La condición analítica que queda por verificar sólo trabaja en un
vector escalar de sitios. No menciona el álgebra de caras ni precios. -/
abbrev Punto (s : ℕ) := Sitio s → ℝ

def L (y : Punto s) : ℝ := (baseCarta P (complejo y)).re + interpola y

def G (y : Punto s) (i : Sitio s) : ℝ :=
  deriv (fun z : ℝ => L P (fun j => y j + z*Campo.t {i} j)) 0

def esc (y : Punto s) : Campo.Vector s := fun j _ => y j

def lee (μ : Campo.Vector s) (Y : Finset (Sitio s)) : Punto s := fun i => μ i Y

def segmento (v w : Punto s) (t : ℝ) : Punto s :=
  fun i => (1-t)*v i+t*w i

def Taylor (R : ℝ) : Prop :=
  ∀ y : Punto s, R/s*(∑ i, |y i|) ≤ 1/4 →
  (∀ (v w : Punto s) (t : ℝ), segmento v w t = y →
    HasDerivAt (fun z => L P (segmento v w z)) (∑ i, G P y i * (w i-v i)) t ∧
    ∀ i, HasDerivAt (fun z => G P (segmento v w z) i)
      (∑ j, H (origen P) (esc y) i j ∅ * (w j-v j)) t) ∧
  ∀ z : Punto s, R/s*((∑ i, |y i|) + ∑ i, |z i|) ≤ 3/4 →
    HasSum (Palabra.eval z ∅ (b (origen P) (esc y)))
      (L P (y+z) - L P y - ∑ i, G P y i*z i)

structure Datos (R C K a : ℝ) : Prop where
  positivo : 0 < ζ
  gamma : 0 < χ
  uno : 1 ≤ R
  radio : ReinasTerna.Borrado.radio 4 ≤ R
  escala : 18/ζ ≤ R
  techo : C = 3*χ+4
  primera : 2*R ≤ K
  segunda : 16*C*R^2 ≤ K
  corto : a ≤ 1/8
  taza : R*a ≤ 1/4
  cambio : Taylor P R

variable {P}
theorem porCara {Y : Finset (Sitio s)} (hy : Y ⊆ A) :
    (∑ i, |lee μ Y i|) ≤ Campo.volumen A d μ := by
  exact sum_le_sum fun i _ => evalua A Prod.fst d (μ i) hy

theorem evaluacion (u : Origen s) (Y : Finset (Sitio s))
    (i : Fin l → Sitio s) :
    b u μ l i Y = b u (esc (lee μ Y)) l i ∅ := by
  simp only [b,termino,esc,lee]

theorem evaluaSerie (u : Origen s) (Y : Finset (Sitio s)) (z : Punto s) :
    Palabra.eval z Y (b u μ) = Palabra.eval z ∅ (b u (esc (lee μ Y))) := by
  funext l
  unfold Palabra.eval
  exact sum_congr rfl fun i _ => congrArg (fun x => x * ∏ j, z (i j)) (evaluacion u Y i)

theorem solo (hd : Datos P R C K a) (hs : 0 < s)
    (hq : R/s * (2*q) ≤ 1/4) :
    Empalme.Derivadas P d q K := by
  have hr := zero_lt_one.trans_le hd.uno
  have hb := hd.gamma
  have hc : 0 ≤ C := by rw [hd.techo]; positivity
  have hu : Acota (origen P) C R := by
    rw [hd.techo]; exact origenPrecio P hs hd.positivo hb hd.uno hd.radio hd.escala
  refine ⟨H (origen P),?_,?_⟩
  · intro x hx i j
    exact hess hu hs hc hr.le
      ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ R/s)).trans hq) hd.segunda i j
  intro x y hx hy t ht Y hY
  let m := Derivada.recta x y t
  have hm : R/s * (∑ i, |lee m Y i|) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left ((porCara hY).trans (Gradiente.dentro hx hy ht))
      (by positivity : 0 ≤ R/s)).trans hq
  obtain ⟨hd₁,hd₂⟩ := (hd.cambio (lee m Y) hm).1 (lee x Y) (lee y Y) t rfl
  refine ⟨hd₁,fun i => ?_⟩
  have he (j : Sitio s) :
      H (origen P) (esc (lee m Y)) i j ∅ = H (origen P) m i j Y :=
    congrArg (fun z => 2*z) (evaluacion (μ:=m) (origen P) Y ![i,j]).symm
  specialize hd₂ i
  simp only [he] at hd₂
  exact hd₂

theorem acotaDesvio (hs : 0 < s) (hr : 0 ≤ R) (hq : R/s * (2*q) ≤ 1/4)
    (hx : Campo.volumen A d μ ≤ 2*q)
    {U Y : Finset (Sitio s)} (hU : (U.card:ℝ) ≤ a*s) (ha : R*a ≤ 1/4) (hY : Y ⊆ A) :
    R/s*((∑ i, |lee μ Y i|) + ∑ i, |Inclinada.delta U μ Y i|) ≤ 3/4 := by
  have hu : R/s * (U.card:ℝ) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ R/s)).trans ?_
    exact (show R/s*(a*s)=R*a by field_simp; ring).le.trans ha
  have he := (porCara hY).trans hx
  have hδ : (∑ i, |Inclinada.delta U μ Y i|) ≤ (U.card:ℝ)+2*q := by
    have hf := sum_le_sum (s:=univ) fun i _ => abs_sub_le (Campo.t U i) 0 (μ i Y)
    simp only [sub_zero,zero_sub,abs_neg,sum_add_distrib,Campo.tam] at hf
    exact hf.trans (add_le_add le_rfl he)
  refine (mul_le_mul_of_nonneg_left (add_le_add he hδ)
    (by positivity : 0 ≤ R/s)).trans ?_
  simp only [mul_add]
  linarith

theorem ambas (hd : Datos P R C K a) (hs : 0 < s)
    (hq : R/s * (2*q) ≤ 1/4) :
    Empalme.Derivadas P d q K ∧
    ∀ μ, Campo.volumen A d μ ≤ 2*q → Empalme.Coeficientes P d a K μ := by
  refine ⟨solo hd hs hq,?_⟩
  intro x hx
  have hr := zero_lt_one.trans_le hd.uno
  have hb := hd.gamma
  have hc : 0 ≤ C := by rw [hd.techo]; positivity
  have hu : Acota (origen P) C R := by
    rw [hd.techo]; exact origenPrecio P hs hd.positivo hb hd.uno hd.radio hd.escala
  have hμ := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ R/s)).trans hq
  refine ⟨b (origen P) x,todos hu hs hc hr.le hμ hd.segunda hd.primera,?_⟩
  intro U hU _ hm Y hY
  have hs' : 8*U.card ≤ s := by
    have he := hm.trans (mul_le_mul_of_nonneg_right hd.corto (Nat.cast_nonneg _))
    exact_mod_cast (show 8*(U.card:ℝ) ≤ s by linarith)
  have he : lee x Y + Inclinada.delta U x Y = Campo.t U := by
    funext i
    simp only [Pi.add_apply,lee,Inclinada.delta]
    ring
  have h := (hd.cambio (lee x Y)
    ((mul_le_mul_of_nonneg_left (porCara hY) (by positivity : 0 ≤ R/s)).trans hμ)).2
    (Inclinada.delta U x Y) (acotaDesvio hs hr.le hq hx hm hd.taza hY)
  rw [he,show L P (Campo.t U) = ReinasC2Gamma.Carta.valor P U from
    restituye P U hs'] at h
  rw [evaluaSerie]
  exact h


open ReinasUnion.Arbol (escala)

/-- Se eligen las constantes antes de la carga y del grado. -/
def radio (ζ : ℝ) := max (max 1 (ReinasTerna.Borrado.radio 4)) (18/ζ)
def coste (ζ χ : ℝ) :=
  max ((2*χ+1)/ζ) (max (2*radio ζ) (16*(3*χ+4)*(radio ζ)^2))
def fraccion (ζ : ℝ) := min (1/8) (1/(4*radio ζ))

theorem radioPos (ζ : ℝ) : 1 ≤ radio ζ :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem constantes (hz : 0 < ζ) (hb : 0 < χ) :
    0 < coste ζ χ ∧ (2*χ+1)/ζ ≤ coste ζ χ ∧
    0 < fraccion ζ ∧ fraccion ζ ≤ 1/8 := by
  have hr := zero_lt_one.trans_le (radioPos ζ)
  exact ⟨lt_of_lt_of_le (by positivity : 0 < (2*χ+1)/ζ) (le_max_left _ _),
    le_max_left _ _,lt_min (by norm_num) (by positivity),min_le_left _ _⟩

theorem datos (hz : 0 < ζ) (hb : 0 < χ) (ht : Taylor P (radio ζ)) :
    Datos P (radio ζ) (3*χ+4) (coste ζ χ) (fraccion ζ) := by
  have hr := zero_lt_one.trans_le (radioPos ζ)
  refine ⟨hz,hb,radioPos ζ,le_trans (le_max_right _ _) (le_max_left _ _),
    le_max_right _ _,rfl,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),min_le_left _ _,?_,ht⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans ?_
  exact (show radio ζ * (1/(4*radio ζ)) = 1/4 by field_simp; ring).le

theorem carga (hs : 0 < s) {ε : ℝ}
    (h : 32*R*escala (4+1)^2*ε ≤ 1) :
    R/s * (2*Aplicacion.masa s ε) ≤ 1/4 := by
  unfold Aplicacion.masa Paso.gasto
  rw [show R/s*(2*(4*escala (4+1)^2*s*ε)) = (32*R*escala (4+1)^2*ε)/4 by field_simp; ring]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem conjunta (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ) {ε : ℝ}
    (h : 32*radio ζ*escala (4+1)^2*ε ≤ 1) (ht : Taylor P (radio ζ)) :
    Empalme.Derivadas P d (Aplicacion.masa s ε) (coste ζ χ) ∧
    ∀ μ, Campo.volumen A d μ ≤ 2*Aplicacion.masa s ε →
      Empalme.Coeficientes P d (fraccion ζ) (coste ζ χ) μ :=
  ambas (datos hz hb ht) hs (carga hs h)


theorem sumaCompleja (y : Punto s) : ‖complejo y‖ = ∑ i, |y i| := by
  rw [PiLp.norm_eq_of_L1]
  change (∑ i, ‖(y i:ℂ)‖) = _
  simp

theorem entra {y : Punto s} (hs : 0 < s) (hz : 0 < ζ)
    (hy : radio ζ/s*(∑ i, |y i|) ≤ 1/4) :
    complejo y ∈ ball (0:E s) (ζ*s) := by
  rw [mem_ball_zero_iff,sumaCompleja]
  have h : (18/ζ)/s * (∑ i, |y i|) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 18/ζ ≤ radio ζ from le_max_right _ _) (by positivity)) (by positivity)).trans hy
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (s:ℝ)),
    div_mul_eq_mul_div,div_le_iff₀ hz] at h
  nlinarith only [h,show 0 < ζ*s by positivity]

def incluye (s : ℕ) : Punto s →ₗ[ℝ] E s where
  toFun := complejo
  map_add' := by
    intro x y
    apply (WithLp.equiv 1 (Sit s → ℂ)).injective
    funext i
    exact Complex.ofReal_add _ _
  map_smul' := by
    intro c x
    apply (WithLp.equiv 1 (Sit s → ℂ)).injective
    funext i
    exact Complex.ofReal_mul c (x i)



theorem analiticaReal (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) {y : Punto s} (hs : 0 < s) (hz : 0 < ζ)
    (hy : radio ζ/s*(∑ i, |y i|) ≤ 1/4) : AnalyticAt ℝ (L P) y := by
  have hc : AnalyticAt ℝ complejo y := (incluye s).toContinuousLinearMap.analyticAt y
  have hf := ((baseAnalitica P _ (entra hs hz hy)).restrictScalars (𝕜:=ℝ)).comp hc
  have hp : AnalyticAt ℝ (interpola (s:=s)) y := by
    unfold interpola
    apply Finset.analyticAt_sum
    intro U _
    apply AnalyticAt.fun_mul analyticAt_const
    apply Finset.analyticAt_prod
    intro i _
    exact analyticAt_pi_iff.mp (show AnalyticAt ℝ (fun x : Punto s => x) y from analyticAt_id) i
  exact ((Complex.reCLM.analyticAt _).comp hf).fun_add hp

theorem direccion (f : Punto s → ℝ) (v w : Punto s) (t : ℝ)
    (hf : DifferentiableAt ℝ f (segmento v w t)) :
    HasDerivAt (fun z => f (segmento v w z))
      (∑ i, fderiv ℝ f (segmento v w t) (Campo.t {i}) * (w i-v i)) t := by
  have h : HasDerivAt (segmento v w) (w-v) t := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun z : ℝ => (1-z)*v i+z*w i) (w i-v i) t
    convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const (v i)).add
      ((hasDerivAt_id' t).mul_const (w i)) using 1
    ring
  have hb : w-v = ∑ i, (w i-v i) • Campo.t {i} := by
    funext i
    simp [Finset.sum_apply,Campo.t,mul_ite]
  have hx := hf.hasFDerivAt.comp_hasDerivAt t h
  rw [hb,map_sum] at hx
  simpa only [Function.comp_apply,map_smul,smul_eq_mul,mul_comm] using hx

theorem gradiente (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) (y : Punto s)
    (hf : DifferentiableAt ℝ (L P) y) (i : Sit s) :
    G P y i = fderiv ℝ (L P) y (Campo.t {i}) := by
  let g := fun z : ℝ => fun j => y j + z*Campo.t {i} j
  have h : HasDerivAt g (Campo.t {i}) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa [g] using ((hasDerivAt_id' (0:ℝ)).mul_const (Campo.t {i} j)).const_add (y j)
  have hd : HasFDerivAt (L P) (fderiv ℝ (L P) y) (g 0) := by
    rw [show g 0 = y by funext j; simp [g]]
    exact hf.hasFDerivAt
  exact (hd.comp_hasDerivAt _ h).deriv

theorem gradAnalitico (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) {y : Punto s}
    (ha : AnalyticAt ℝ (L P) y) (i : Sit s) :
    AnalyticAt ℝ (fun x => G P x i) y := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (Campo.t {i})
  refine ((ev.analyticAt _).comp ha.fderiv).congr ?_
  filter_upwards [ha.eventually_analyticAt] with x hx
  exact (gradiente P x hx.differentiableAt i).symm

/-- Las dos identidades escalares que bastan para aplicar la cota conjunta.
Se pide la hessiana sólo en pares de ejes, sin estimación alguna. -/
def Cambio (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) : Prop :=
  ∀ y : Punto s, radio ζ/s*(∑ i, |y i|) ≤ 1/4 →
  (∀ i j, fderiv ℝ (fun x => G P x i) y (Campo.t {j}) = H (origen P) (esc y) i j ∅) ∧
  ∀ z : Punto s, radio ζ/s*((∑ i, |y i|) + ∑ i, |z i|) ≤ 3/4 →
    HasSum (Palabra.eval z ∅ (b (origen P) (esc y)))
      (L P (y+z) - L P y - ∑ i, G P y i*z i)

theorem deCambio (hs : 0 < s) (hz : 0 < ζ) (hc : Cambio P) :
    Taylor P (radio ζ) := by
  intro y hy
  refine ⟨?_,(hc y hy).2⟩
  intro v w t he
  subst y
  have ha := analiticaReal P hs hz hy
  have hf := ha.differentiableAt
  constructor
  · simp only [gradiente P _ hf]
    exact direccion (L P) v w t hf
  intro i
  have hi := (gradAnalitico P ha i).differentiableAt
  have hij := (hc _ hy).1 i
  simp only [←hij]
  exact direccion (fun x => G P x i) v w t hi

/-- Identificación del tensor del origen, con las posiciones repetidas. -/
theorem jetIgual {f : E s → ℂ} (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (l : ℕ) (i : Fin l → Sitio s) (z : E s) (hz : z ∈ ball 0 R) :
    jet f l i z = iteratedFDeriv ℂ l f z (fun j => borra {i j}) := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    have h : jet f l (Fin.tail i) =ᶠ[𝓝 z]
        fun x => iteratedFDeriv ℂ l f x (fun j => borra {Fin.tail i j}) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact ih _ _ hx
    have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ l f) z := by
      rw [← differentiableWithinAt_univ,← iteratedFDerivWithin_univ]
      have hc : ContDiffWithinAt ℂ (↑(l+1:ℕ)) f Set.univ z :=
        (ha z hz).contDiffAt.contDiffWithinAt
      exact hc.differentiableWithinAt_iteratedFDerivWithin
        (Nat.cast_lt.mpr (Nat.lt_succ_self _)) (by simp [uniqueDiffOn_univ])
    simp only [jet]
    rw [h.fderiv_eq (𝕜:=ℂ)]
    exact fderiv_continuousMultilinear_apply_const_apply hd
      (fun j => borra {Fin.tail i j}) (borra {i 0})

theorem simetria {f : E s → ℂ} (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (l : ℕ) (i : Fin l → Sitio s) (z : E s) (hz : z ∈ ball 0 R) (π : Equiv.Perm (Fin l)) :
    jet f l (i ∘ π) z = jet f l i z := by
  rw [jetIgual ha _ _ _ hz,jetIgual ha _ _ _ hz]
  exact ContDiffAt.iteratedFDeriv_comp_perm (ha z hz).contDiffAt
    (fun j => borra {i j}) π

theorem simetriaOrigen (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (l : ℕ) (i : Fin l → Sitio s) (π : Equiv.Perm (Fin l)) :
    origen P l (i ∘ π) = origen P l i := by
  have h : univ.image (i ∘ π) = univ.image i := by
    rw [← Finset.image_image,Finset.image_univ_of_surjective π.surjective]
  have he := simetria (baseAnalitica P) l i 0 (mem_ball_self (by positivity)) π
  simp only [origen,analitica,factorial,h,he]

end
end ReinasC2Radios.Traslado
