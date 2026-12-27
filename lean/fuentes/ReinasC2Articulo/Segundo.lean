import ReinasC2Articulo.Corte
import ReinasTasas.MallaJet
import ReinasMetas.Traspaso
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ReinasC2Articulo.Segundo
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

/-- Las dos sucesiones estacionarias del apéndice del predictor. -/
def C1 (d₀ d₁ : ℝ) : Prop :=
  Plano (estacionarios Efis Lfis bfis 1) d₀ ∧
    Tendsto (estacionarios Efis Lfis bfis 2) atTop (𝓝 d₁)

/-- Las dos sucesiones del corolario de malla con la normalización del artículo. -/
def B (τ₂ τ₃ : ℝ) : Prop :=
  Plano (fun n : ℕ => (n:ℝ)^1 * sumaFis 1 n) τ₂ ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2 * sumaFis 2 n) atTop (𝓝 τ₃)

theorem mallaFisica : ∃ τ₂ τ₃ : ℝ, B τ₂ τ₃ := by
  obtain ⟨c,K,p,hT,hp⟩ := tablasRaiz
  obtain ⟨⟨a,ha⟩,b,hb⟩ := ReinasCoste.filasC2Desde c K p tablaRaiz hT hp
  refine ⟨a,b,ReinasTasas.cambiaPlano ?_ ha,hb.congr' ?_⟩
  · filter_upwards [coincideRaiz raizEnLazos] with n hn
    exact congrArg (fun v => (n:ℝ)^1 * v) (hn 1).symm
  · filter_upwards [coincideRaiz raizEnLazos] with n hn
    exact congrArg (fun v => (n:ℝ)^2 * v) (hn 2).symm

/-- Dos valores en el fondo de torres de tamaño uno bastan en este orden.
Se mantienen los sumandos originales. -/
theorem fondoIff : FondoDos ↔
    torresB 1 1 = coefStirling 1 ∧ torresB 2 1 = coefStirling 2 := by
  constructor
  · intro h
    obtain ⟨n,hn,hp⟩ := (h.and (eventually_ge_atTop 1)).exists
    have H (i : ℕ) (hi : i < 2) : torresB (i+1) 1 = coefStirling (i+1) := by
      rw [← torresEscala (i+1) n hp, hn i hi, mul_div_cancel₀ _ (by positivity)]
    exact ⟨H 0 (by decide),H 1 (by decide)⟩
  · rintro ⟨ha,hb⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro i hi
    rw [eq_div_iff (by positivity : (n:ℝ)^(i+1) ≠ 0),mul_comm,torresEscala (i+1) n hn]
    interval_cases i
    · exact ha
    · exact hb

/-- Une el resto de la transferencia a la raíz con el resto conjunto de Taylor. -/
theorem descomposicion (ht : Corte.T) : TransferidaDos predictorFis filaN := by
  have he : ErrorO 3 (ReinasPuente.defecto 2) := ReinasTramo.c5K 2 (by decide)
  have hh := sumarError (precioDefecto (k:=2) (by decide) ht.2) he
  refine ⟨ht.1,?_⟩
  simpa only [sub_add_cancel] using hh

/-- Combinación final de (T), (B) y (C1), manteniendo el fondo absoluto
del lema background. Ninguna hipótesis sobre la constante del artículo 5. -/
theorem expansion {d₀ d₁ τ₂ τ₃ : ℝ} (ht : Corte.T) (hf : FondoDos)
    (hd : C1 d₀ d₁) (hb : B τ₂ τ₃) :
    ConcluyeDos predictorFis (d₀+τ₂) (d₁+τ₃) := by
  obtain ⟨hf₁,hf₂⟩ := fondoIff.mp hf
  have u := (ReinasPuente.limitePlano hd.1).add (ReinasPuente.limitePlano hb.1)
  have v := hd.2.add hb.2
  have H := u.add v
  rw [zero_add,zero_add] at H
  apply (ReinasDiscrepancia.criterioUnido (descomposicion ht)).mpr
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(normalizacion 1 n (by decide) hn).2,(normalizacion 2 n (by decide) hn).2]
  simp only [ReinasPuente.salto,hf₁,hf₂,sub_self,add_zero]
  change _ = (n:ℝ)*(junta (estacionarios Efis Lfis bfis) sumaFis 1 n - _) +
      junta (estacionarios Efis Lfis bfis) sumaFis 2 n
  unfold junta
  ring

theorem existencia (ht : Corte.T) (hf : FondoDos) (hc : LeyFilasEstacionarias) :
    ObjetivoFinal := by
  obtain ⟨d₀,d₁,h₀,h₁⟩ := hc
  obtain ⟨a,b,hab⟩ := mallaFisica
  exact ⟨_,_,expansion ht hf (d₀:=d₀) (d₁:=d₁) ⟨h₀,h₁⟩ hab⟩

theorem primero {x y : ℝ} (h : ConcluyeDos predictorFis x y) : ReinasMetas.PrimeroFisico x := by
  have hz := h.2.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (show Tendsto (fun n : ℕ => x + (n:ℝ)^2 *
      (residuoLog Q predictorFis n - x/n) / n) atTop (𝓝 x) from by
      simpa only [add_zero] using hz.const_add x).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n:ℝ) ≠ 0 := by positivity
  unfold ReinasMetas.fis
  field_simp
  <;> ring

/-- Última frase del corolario del artículo. La exponenciación añade x²/2. -/
theorem razon {x y : ℝ} (h : ConcluyeDos predictorFis x y) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (Q n / Real.exp (predictorCanonico n) - 1 - x/n)) atTop (𝓝 (y + x^2/2)) := by
  let r := residuoLog Q predictorFis
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)*r n) atTop (𝓝 x) := primero h
  have h₀ : Tendsto r atTop (𝓝 0) := by
    apply (h₁.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  have h₂ : Tendsto (fun n : ℕ => (r n)^2 * (n:ℝ)^2) atTop (𝓝 (x^2)) := by
    simpa only [mul_pow,mul_comm] using h₁.pow 2
  have h₃ := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto h₀).mul_isBigO
    (Asymptotics.isBigO_refl (fun n : ℕ => (n:ℝ)^2) atTop)
  have h₄ := h₃.tendsto_zero_of_tendsto h₂
  have h₅ := (h.2.add (h₂.div_const 2)).add h₄
  rw [add_zero] at h₅
  obtain ⟨N,hN⟩ := h.1
  apply h₅.congr'
  filter_upwards [ReinasMetas.identidadCanonica,eventually_ge_atTop N] with n hn hp
  have he : Real.exp (r n) = Q n / Real.exp (predictorCanonico n) := by
    rw [show r n = Real.log (Q n) - predictorFis n from rfl,Real.exp_sub,Real.exp_log (hN n hp),hn]
  simp only [Function.comp_apply,sum_range_succ,sum_range_zero,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,he]
  dsimp only [r]
  ring

/-- E′. El artículo 5 sólo se importa aquí por su enunciado de primer orden. -/
theorem identificacion {d₀ d₁ τ₂ τ₃ c : ℝ} (ht : Corte.T) (hf : FondoDos)
    (hd : C1 d₀ d₁) (hb : B τ₂ τ₃)
    (h5 : Tendsto (fun n : ℕ => (n:ℝ)*residuoLog Q predictorCanonico n) atTop (𝓝 c)) :
    d₀+τ₂ = c ∧ ConcluyeDos predictorFis c (d₁+τ₃) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (Q n / Real.exp (predictorCanonico n) - 1 - c/n)) atTop (𝓝 ((d₁+τ₃) + c^2/2)) := by
  have he := expansion ht hf hd hb
  have e := tendsto_nhds_unique (primero he) ((ReinasMetas.primeroCanonico c).mpr h5)
  subst c
  exact ⟨rfl,he,razon he⟩

end
end ReinasC2Articulo.Segundo
