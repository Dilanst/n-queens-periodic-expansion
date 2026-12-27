import ReinasContinuacion.FisicoCierre
import ReinasMetas.Enlace
import ReinasMetas.Doble
import ReinasMomentos.Clases

namespace ReinasMetas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasTasas ReinasInserta ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasDiscos
noncomputable section
open scoped Classical
set_option maxHeartbeats 4000000

def fis (n : ℕ) := residuoLog Q predictorFis n
def F (n : ℕ) := Malla.juntaExterior 0 n

/-- El resto de malla desaparece a la escala conjunta, antes de pedir
    que exista ninguna de las dos constantes. -/
theorem restaMalla :
    Tendsto (fun n : ℕ => sumaM n - n*costeLocal - F n) atTop (𝓝 0) := by
  have h := (((errorComun.add puenteComunV).add (restoMuestreado (costeLocal+0))).add
    (restoReducido 0)).add (Malla.restoExterior 0)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  rw [sumaPorPares hn hd]
  unfold F
  ring

theorem restaFisica (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * fis n - ((n:ℝ)*filaN 1 n + filaN 2 n))
      atTop (𝓝 0) := by
  obtain ⟨C,N,_,h⟩ := (traslado hf hl).2
  apply limiteEscaladoPorClase (C:=C) (N:=N) (g:=fun m => m) (fun _ => le_rfl)
  intro n hn hp
  have p : 0 < (n:ℝ) := by exact_mod_cast hp
  have hb := h n hn hp
  change |residuoLog Q predictorFis n - parcial filaN 2 n| ≤ C/(n:ℝ)^3 at hb
  rw [dosFilasParcial] at hb
  rw [sub_zero,show (n:ℝ)^2 * fis n - ((n:ℝ)*filaN 1 n + filaN 2 n) =
      (n:ℝ)^2 * (residuoLog Q predictorFis n - (filaN 1 n / n + filaN 2 n / (n:ℝ)^2)) by
        unfold fis; field_simp; ring,abs_mul,abs_of_pos (pow_pos p 2)]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ))).trans_eq (by field_simp; ring)

/-- Las dos constantes se fijan a partir de los lazos de la raíz,
    independientemente de la convergencia de la malla. -/
theorem desplazamientoReal :
    ∃ c d : ℝ, Tendsto (fun n : ℕ => (n:ℝ) * filaN 1 n + filaN 2 n - n*c - F n)
      atTop (𝓝 d) := by
  obtain ⟨c₀,K,p,hT,hp⟩ := tablasRaiz
  obtain ⟨⟨c,hc⟩,d,hd⟩ := ReinasCoste.filasC2Desde c₀ K p tablaRaiz hT hp
  refine ⟨costeLocal + c + ReinasPuente.salto 1,d + ReinasPuente.salto 2,?_⟩
  have h := (((limitePlano hc).add hd).add restaMalla).add_const (ReinasPuente.salto 2)
  rw [zero_add,add_zero] at h
  apply h.congr'
  filter_upwards [coincideRaiz raizEnLazos,dosFilas,filasFijas,eventually_ge_atTop 1]
    with n hn h₁ h₂ hp'
  rw [(ReinasPuente.normalizacion 1 n (by decide) hp').2,
      (ReinasPuente.normalizacion 2 n (by decide) hp').2]
  change _ = (n:ℝ)* (junta (estacionarios Efis Lfis bfis) sumaFis 1 n + _) +
    (junta (estacionarios Efis Lfis bfis) sumaFis 2 n + _) - _ - _
  simp only [junta,sumaM,hn,h₁.1,h₁.2,h₂.1,h₂.2,bLazos]
  ring

def corrUno := desplazamientoReal.choose
def corrDos := desplazamientoReal.choose_spec.choose

theorem enlaceReal (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * fis n - n*corrUno - F n) atTop (𝓝 corrDos) := by
  have h := (restaFisica hf hl).add desplazamientoReal.choose_spec.choose_spec
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  unfold corrUno
  ring

/-- Forma exacta del primer orden que se necesitaría del artículo 5. -/
def PrimeroFisico (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*fis n) atTop (𝓝 x)


theorem identidadCanonica : predictorFis =ᶠ[atTop] predictorCanonico := by
  filter_upwards [ReinasPuente.puntoEnRaiz,eventually_ge_atTop 1] with n h hp
  exact leyPredictorCanonico n hp h

theorem primeroCanonico (x : ℝ) :
    PrimeroFisico x ↔ Tendsto (fun n : ℕ => (n:ℝ) *
      residuoLog Q predictorCanonico n) atTop (𝓝 x) := by
  unfold PrimeroFisico
  apply tendsto_congr'
  filter_upwards [identidadCanonica] with n hn
  simp only [fis,residuoLog,hn]

theorem recibePrimero (hf : FilaCuarta 3) (hl : LlegaTres 2) {x : ℝ}
    (h : PrimeroFisico x) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (x-corrUno)) := by
  have t := (enlaceReal hf hl).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold PrimeroFisico at h
  have v := (h.sub_const corrUno).sub t
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

def diferenciaDoble (n : ℕ) := 2*F n - F (2*n)

/-- El coeficiente de segundo orden queda determinado por una sola
    diferencia si se conoce el primer orden, incluso sin tasa. -/
theorem desdeArticulo (hf : FilaCuarta 3) (hl : LlegaTres 2) {x : ℝ}
    (h : PrimeroFisico x) (b : ℝ) :
    ConcluyeDos predictorFis x (b+corrDos) ↔
      Tendsto diferenciaDoble atTop (𝓝 b) := by
  unfold diferenciaDoble
  rw [← Doble.duplicacionIff b (recibePrimero hf hl h)]
  constructor
  · intro hd
    have v := hd.2.sub (enlaceReal hf hl)
    rw [add_sub_cancel_right] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : (n:ℝ) ≠ 0 := by positivity
    unfold fis
    field_simp
    ring
  · intro hd
    refine ⟨(traslado hf hl).1,?_⟩
    apply (hd.add (enlaceReal hf hl)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : (n:ℝ) ≠ 0 := by positivity
    unfold fis
    field_simp
    ring

theorem desdeCanonico (hf : FilaCuarta 3) (hl : LlegaTres 2) {x : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ) * residuoLog Q predictorCanonico n) atTop (𝓝 x))
    (b : ℝ) :
    ConcluyeDos predictorFis x (b+corrDos) ↔
      Tendsto diferenciaDoble atTop (𝓝 b) :=
  desdeArticulo hf hl ((primeroCanonico x).mpr h) b

end
end ReinasMetas

