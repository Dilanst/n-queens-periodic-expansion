import ReinasRefina.Acopla
import ReinasRefina.FilasMotor
import ReinasRefina.MarcosMomentos
namespace ReinasRefina.Cierre
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


open ReinasDoble.Reduccion ReinasRefina.Centros

/-- La primera media de malla tiene un límite con tasa, sin hipótesis
sobre las trayectorias, el operador de llegada ni el segundo coeficiente. -/
theorem limitePrimero :
    ∃ a D : ℝ, Tendsto media atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |media n - a| ≤ D/n :=
  limiteMediaFisica fisicoIntegradoC

def principal : ℝ := limitePrimero.choose

theorem converge : Tendsto media atTop (𝓝 principal) :=
  limitePrimero.choose_spec.choose_spec.1

theorem acotacionConjunta :
    ∃ U : ℝ, ∀ᶠ n : ℕ in atTop, |limpia n - n*principal| ≤ U := by
  obtain ⟨D,_,hd⟩ := limitePrimero.choose_spec
  obtain ⟨B,_,hb⟩ := variacionAcotada fisicoIntegradoC
  obtain ⟨C,_,hc⟩ := cuboAcotado simplifica.choose_spec.choose_spec.1
  refine ⟨D+B+C,?_⟩
  filter_upwards [hd,hb,hc,eventually_gt_atTop 0] with n h k j hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have t : |(n:ℝ)*(media n-principal)| ≤ D := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    exact (le_div_iff₀ hp).mp h
  have e : limpia n - n*principal =
      n*(media n-principal) + variacion perfilIntegradoC nucleoIntegradoC.J n + segundaBase n := by
    unfold limpia media; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t k)) j)

/-- El paso de transferencia es explícito. Este lema sólo afirma acotación
del coeficiente efectivo, no unicidad de su valor de adherencia. -/
def efectivo (n : ℕ) := (n:ℝ)^2 * ReinasMetas.fis n - n*(principal+corrUno)

theorem segundoAcotado (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ∃ U : ℝ, ∀ᶠ n : ℕ in atTop, |efectivo n| ≤ U := by
  obtain ⟨U,hu⟩ := acotacionConjunta
  have eq := (enlaceReal hf hl).add resto
  rw [add_zero] at eq
  refine ⟨(|corrDos|+1)+U,?_⟩
  filter_upwards [hu,eq.abs.eventually (gt_mem_nhds (show |corrDos| < |corrDos|+1 by linarith))]
    with n hn hz
  have e : efectivo n =
      ((n:ℝ)^2 * ReinasMetas.fis n - n*corrUno - ReinasMetas.F n +
        (ReinasMetas.F n - limpia n)) + (limpia n - n*principal) := by
    unfold efectivo; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (le_of_lt hz) hn)

theorem restoDos (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ∃ U : ℝ, ∀ᶠ n : ℕ in atTop,
      |ReinasMetas.fis n - (principal+corrUno)/n| ≤ U/(n:ℝ)^2 := by
  obtain ⟨U,hu⟩ := segundoAcotado hf hl
  refine ⟨U,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n h hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have e : ReinasMetas.fis n - (principal+corrUno)/n = efectivo n / (n:ℝ)^2 := by
    unfold efectivo; field_simp; ring
  rw [e,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem subsucesion (hf : FilaCuarta 3) (hl : LlegaTres 2) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) :
    ∃ b : ℝ, ∃ v : ℕ → ℕ, StrictMono v ∧
      Tendsto (fun k => efectivo (u (v k))) atTop (𝓝 b) := by
  obtain ⟨U,hU⟩ := segundoAcotado hf hl
  have hb : ∀ᶠ k : ℕ in atTop, efectivo (u k) ∈ Set.Icc (-U) U :=
    (hu.eventually hU).mono fun _ hx => abs_le.mp hx
  obtain ⟨b,_,v,hv,h⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨b,v,hv,h⟩

theorem unicoLimite (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto doble atTop (𝓝 b) := by
  rw [porFactores hf hl, and_iff_right ReinasRefina.Centros.estabilidad]

theorem identifica (hf : FilaCuarta 3) (hl : LlegaTres 2) (b : ℝ) :
    ConcluyeDos predictorFis (principal+corrUno) (b+corrDos) ↔
      Tendsto doble atTop (𝓝 b) := by
  rw [coeficientes hf hl, and_iff_right converge]

theorem porMotor (h : ReinasRefina.RestoFilas) (hl : LlegaTres 2) {b : ℝ}
    (hb : Tendsto doble atTop (𝓝 b)) :
    ConcluyeDos predictorFis (principal+corrUno) (b+corrDos) :=
  (identifica (filaDeMotores h) hl b).mpr hb

end
end ReinasRefina.Cierre

