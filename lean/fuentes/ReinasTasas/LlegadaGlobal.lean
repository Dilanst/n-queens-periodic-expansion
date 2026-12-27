import ReinasTasas.LlegadaFase
import ReinasTasas.Margen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

namespace ReinasTasas
open Finset ReinasTrayecto ReinasMascara
open ReinasFila ReinasFila.Fisico ReinasEstabilidad ReinasPaso ReinasPuente
open ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {n : ℕ} {L : Finset ℕ}

/-- Suma de los cuadrados de las distancias al entero más próximo.
Cada lectura se reduce después de sumar las líneas del átomo. -/
def energiaCircular (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (v : Fin L.card → ℝ) : ℝ :=
  ∑ a, p a * (ReinasMascara.lectura (inc n L) v a -
    round (ReinasMascara.lectura (inc n L) v a))^2

theorem decaeEntero (x : ℝ) (k : ℤ) (h : |x-k| ≤ 1/2) :
    Real.cos (2*Real.pi*x) - 1 ≤ -8*(x-k)^2 := by
  have hp := Real.pi_pos
  have hx : |2*Real.pi*(x-k)| ≤ Real.pi := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)]
  have hc := Real.cos_le_one_sub_mul_cos_sq hx
  rw [show 2*Real.pi*(x-k) = 2*Real.pi*x - k*(2*Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi] at hc
  have he : 2 / Real.pi^2 * (2*Real.pi*x - k*(2*Real.pi))^2 = 8*(x-k)^2 := by
    field_simp
    ring
  rw [he] at hc
  linarith

/-- Dominación válida en todo el toro mediante la desigualdad de Jordan. -/
theorem decaeGlobal {p : Ind n L → ℝ} (hp : EsPunto n L 0 p) (v : Fin L.card → ℝ) :
    ‖Complex.exp (exponenteUnos n L p v)‖ ≤ Real.exp (-8 * energiaCircular n L p v) := by
  rw [Complex.norm_exp,Real.exp_le_exp,exponenteUnos,Complex.re_sum,energiaCircular,mul_sum]
  apply sum_le_sum
  intro a _
  let x := ReinasMascara.lectura (inc n L) v a
  have he : anguloAtomo n L v a = ((2*Real.pi*x : ℝ) : ℂ) * Complex.I := by
    unfold anguloAtomo
    push_cast
    dsimp only [x]
    ring
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.one_re,Complex.exp_re,Complex.I_re,Complex.I_im,
    mul_zero,Complex.mul_im,mul_one,add_zero,Real.exp_zero,one_mul]
  exact (mul_le_mul_of_nonneg_left (decaeEntero x (round x) (abs_sub_round x))
    (hp.pos a).le).trans_eq (by dsimp only [x]; ring)

theorem circularResta (x y : ℝ) :
    (x-y-round (x-y))^2 ≤ 2 * ((x-round x)^2 + (y-round y)^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (round_le (x-y) (round x - round y)) 2
  rw [sq_abs,sq_abs,Int.cast_sub] at h
  apply h.trans
  nlinarith only [sq_nonneg ((x-round x) + (y-round y))]

theorem energiaResta {p : Ind n L → ℝ} (hp : EsPunto n L 0 p) (v w : Fin L.card → ℝ) :
    energiaCircular n L p (v-w) ≤ 2 * (energiaCircular n L p v + energiaCircular n L p w) := by
  unfold energiaCircular
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro a _
  have hlect : ReinasMascara.lectura (inc n L) (v-w) a =
      ReinasMascara.lectura (inc n L) v a - ReinasMascara.lectura (inc n L) w a := by
    simp only [ReinasMascara.lectura,Pi.sub_apply,sum_sub_distrib]
  rw [hlect,← mul_add,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (circularResta _ _) (hp.pos a).le

/-- Dos fases arbitrarias, incluso en regiones distintas o lejos del origen. -/
theorem dosFases {p : Ind n L → ℝ} (hp : EsPunto n L 0 p) (v w : Fin L.card → ℝ) :
    ‖Complex.exp (exponenteUnos n L p v)‖ * ‖Complex.exp (exponenteUnos n L p w)‖ ≤
      Real.exp (-4 * energiaCircular n L p (v-w)) := by
  refine (mul_le_mul (decaeGlobal hp v) (decaeGlobal hp w) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [energiaResta hp v w]

theorem energiaSinVuelta (p : Ind n L → ℝ) (v : Fin L.card → ℝ)
    (h : ∀ a, |ReinasMascara.lectura (inc n L) v a| < 1/2) :
    energiaCircular n L p v = energia (inc n L) univ p v := by
  apply sum_congr rfl
  intro a _
  have ha := abs_lt.mp (h a)
  rw [round_eq_zero_iff.mpr ⟨ha.1.le,ha.2⟩,Int.cast_zero,sub_zero]

/-- La restricción a una vecindad solo se impone a la diferencia.
El centro de la pareja es libre. -/
theorem dosFasesTransversales {p : Ind n L → ℝ} (hp : EsPunto n L 0 p)
    {γ : ℝ} (hg : brecha (inc n L) univ univ p (polar n L) γ)
    (v w : Fin L.card → ℝ) (ht : ∑ i, polar n L i * (v i - w i) = 0)
    (h : ∀ a, |ReinasMascara.lectura (inc n L) (v-w) a| < 1/2) :
    ‖Complex.exp (exponenteUnos n L p v)‖ * ‖Complex.exp (exponenteUnos n L p w)‖ ≤
      Real.exp (-(4 * γ * ∑ i, (v i - w i)^2)) := by
  have hgap := hg (v-w) ⟨fun i hi => (hi (mem_univ _)).elim,ht⟩
  simp only [Pi.sub_apply] at hgap
  refine (dosFases hp v w).trans ?_
  rw [energiaSinVuelta p _ h,Real.exp_le_exp]
  linarith only [hgap]

/-- Brecha y control de la fase en todas las máscaras del tubo.
La tasa se elige antes de b, del radio y del tamaño de malla. -/
theorem brechaFaseFisica :
    ∃ γ : ℝ, 0 < γ ∧ ∀ b : ℝ, 0 < b → b < 1 →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n →
      ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < 2*ρ →
      let L := vivas π t z
      let p := puntoEscala n L 0
      EsPunto n L 0 p ∧ brecha (inc n L) univ univ p (polar n L) γ ∧
      (∀ v : Fin L.card → ℝ, (∑ i, polar n L i * v i) = 0 →
        (∀ a, ‖anguloAtomo n L v a‖ ≤ 1/8) →
        ‖Complex.exp (exponenteUnos n L p v)‖ ≤ Real.exp (-(Real.pi^2 * γ * ∑ i, v i^2))) ∧
      ∀ (v w : Fin L.card → ℝ), (∑ i, polar n L i * (v i - w i)) = 0 →
        (∀ a, |ReinasMascara.lectura (inc n L) (v-w) a| < 1/2) →
        ‖Complex.exp (exponenteUnos n L p v)‖ * ‖Complex.exp (exponenteUnos n L p w)‖ ≤
          Real.exp (-(4 * γ * ∑ i, (v i - w i)^2)) := by
  obtain ⟨C,c,γ,hC,hc,hγ,hγ1,h⟩ := reconstruccionFisica
  refine ⟨ReinasMascara.pleno c γ / 2,by unfold ReinasMascara.pleno; positivity,?_⟩
  intro b hb hb'
  obtain ⟨ρ₀,hρ₀,hρ⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨ε,N₁,_,hN₁⟩ := ReinasMascara.epsilonUniforme hC hb hc hγ hγ1
  refine ⟨ρ₀,hρ₀,fun ρ hr hr' => ?_⟩
  obtain ⟨m₀,hm⟩ := hρ ρ hr hr'
  refine ⟨m₀,fun m hm' => ?_⟩
  obtain ⟨N₂,hN₂⟩ := hm m hm'
  refine ⟨N₀+N₁+N₂,?_⟩
  intro n hn hn' π t ht z hz hd
  obtain ⟨_,hlt,hbn⟩ := hN₀ n (by omega) hn'
  have hR := hN₂ n (by omega) hn' π t ht z hz hd
  have hpre := padreReal (ht.trans_lt hlt).le hz (hbn t ht) (reconstruyeTC hR)
  have hreg := ReinasMascara.puente hn' hC hb hγ hγ1 hpre
  have hδ : 0 ≤ (C/b)/(n:ℝ) := by positivity
  have hband := ReinasMascara.bandaPadre hδ hc hγ hreg
  obtain ⟨_,hε,hctrl⟩ := hN₁ n (by omega) hn'
  obtain ⟨hp,_,hBp⟩ := comparaPoisson hδ hε hreg.pos hband (hctrl (seis π t z) hpre).1
  exact ⟨hp,hBp.gap,decaeFase hp hBp.gap,dosFasesTransversales hp hBp.gap⟩

open MeasureTheory
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [UnitAddCircle]⟩

def nucleoUnos (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ)
    (x : UnitAddTorus (Fin L.card)) : ℂ :=
  mFourier (-1) x * Complex.exp (∑ a, (p a : ℂ) * (mFourier (frecuenciaAtomo n L a) x - 1))

theorem continuoNucleo (p : Ind n L → ℝ) : Continuous (nucleoUnos n L p) := by
  unfold nucleoUnos
  apply Continuous.mul (mFourier _).continuous
  apply Complex.continuous_exp.comp
  apply continuous_finset_sum
  intro a _
  exact continuous_const.mul ((mFourier _).continuous.sub continuous_const)

/-- Región definida sobre el toro, independiente del representante real. -/
def regionFase (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (D : ℝ) :
    Set (UnitAddTorus (Fin L.card)) :=
  {x | Real.exp (-D) < ‖nucleoUnos n L p x‖}

theorem energiaEnRegion {p : Ind n L → ℝ} (hp : EsPunto n L 0 p) (D : ℝ)
    (v : Fin L.card → ℝ) (hv : (fun j => (v j : UnitAddCircle)) ∈ regionFase n L p D) :
    8 * energiaCircular n L p v < D := by
  change Real.exp (-D) < ‖nucleoUnos n L p (fun j => (v j : UnitAddCircle))‖ at hv
  rw [nucleoUnos,centraFase hp] at hv
  linarith only [Real.exp_lt_exp.mp (hv.trans_le (decaeGlobal hp v))]

def integralRecortada (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (D : ℝ) : ℂ :=
  ∫ x in regionFase n L p D, nucleoUnos n L p x

theorem descartaExterior (p : Ind n L → ℝ) (D : ℝ) :
    ‖(masaUnos n L p : ℂ) - integralRecortada n L p D‖ ≤ Real.exp (-D) := by
  let U := regionFase n L p D
  let F := nucleoUnos n L p
  have hf : Continuous F := continuoNucleo p
  have hU : MeasurableSet U := (isOpen_lt continuous_const hf.norm).measurableSet
  have hi : Integrable F volume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have he : (masaUnos n L p : ℂ) - integralRecortada n L p D = ∫ x in Uᶜ, F x := by
    rw [sub_eq_iff_eq_add,add_comm,← integralUnos_eq]
    exact (integral_add_compl hU hi).symm
  rw [he]
  have hb (x) (hx : x ∈ Uᶜ) : ‖F x‖ ≤ Real.exp (-D) := le_of_not_gt hx
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb).trans ?_
  exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

/-- Error relativo de la región retenida a cualquier orden. El umbral
incorpora el exponente de normalización antes de estimar el exterior. -/
theorem cortaNormalizada (hn : 0 < n) (p : Ind n L → ℝ) (y : ℝ) (k : ℕ) :
    |masaUnos n L p * Real.exp y -
      (integralRecortada n L p (y + Real.log ((n:ℝ)^k))).re * Real.exp y| ≤ 1 / (n:ℝ)^k := by
  let D := y + Real.log ((n:ℝ)^k)
  have he := (Complex.abs_re_le_norm _).trans (descartaExterior p D)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  rw [← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos y).le).trans_eq ?_
  rw [← Real.exp_add,show -D + y = -Real.log ((n:ℝ)^k) by unfold D; ring,
    Real.exp_neg,Real.exp_log (by positivity),one_div]

def umbralFase (n s : ℕ) (L : Finset ℕ) : ℝ :=
  ((L.card:ℝ) - logRef n s L) + Real.log ((n:ℝ)^3)

def cocienteCorto (n s : ℕ) (L : Finset ℕ) : ℝ :=
  (integralRecortada n L (puntoEscala n L 0) (umbralFase n s L)).re *
    Real.exp ((L.card:ℝ) - logRef n s L)

theorem cortaCociente (hn : 0 < n) (s : ℕ) (L : Finset ℕ) :
    |cociente n s L - cocienteCorto n s L| ≤ 1 / (n:ℝ)^3 :=
  cortaNormalizada hn (puntoEscala n L 0) ((L.card:ℝ) - logRef n s L) 3

def PruebaCociente (f : ℕ → ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z,
        ParcialLegal π (parada b n) z → totalTC (Dfis m n) π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z (masaBethe n (vivas π (parada b n) z)) (M*α) →
        |f n (n-parada b n) (vivas π (parada b n) z) - 1| ≤ C / (n:ℝ)^3

theorem cambiaCociente {f g : ℕ → ℕ → Finset ℕ → ℝ}
    (hd : ∀ {n : ℕ}, 0 < n → ∀ s L, |f n s L - g n s L| ≤ 1 / (n:ℝ)^3) :
    PruebaCociente f → PruebaCociente g := by
  intro h M hM
  obtain ⟨α₀,hα₀,ha⟩ := h M hM
  refine ⟨α₀,hα₀,fun α hα hα' b hb hb' => ?_⟩
  obtain ⟨ρ₀,hρ₀,hr⟩ := ha α hα hα' b hb hb'
  refine ⟨ρ₀,hρ₀,fun ρ hρ hρ' hs => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hr ρ hρ hρ' hs
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := hm₀ m hm
  refine ⟨1+C,by positivity,N,?_⟩
  intro n hn h0 π z hz ht hco hba
  let s := n - parada b n
  let L := vivas π (parada b n) z
  rw [add_div]
  refine (abs_sub_le (g n s L) (f n s L) 1).trans ?_
  rw [abs_sub_comm (g n s L)]
  exact add_le_add (hd h0 s L) (hN n hn h0 π z hz ht hco hba)

/-- Resta estimar la integral recortada. El coste del complemento solo
añade una unidad a la constante, en cada sentido de la equivalencia. -/
def IntegralTres : Prop := PruebaCociente cocienteCorto

theorem integralTresIff : MargenTres ↔ IntegralTres := by
  change PruebaCociente cociente ↔ PruebaCociente cocienteCorto
  refine ⟨cambiaCociente cortaCociente,cambiaCociente ?_⟩
  intro n hn s L
  rw [abs_sub_comm]
  exact cortaCociente hn s L

end
end ReinasTasas
