import ReinasFirmada.Firmas
import ReinasFirmada.Simetria
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


variable {n : ℕ} {P : Perfil} {N : NucleoL}

open ReinasDoble.Reduccion ReinasRefina.Cierre

/-- Función fija de las dos coordenadas, independiente del índice de malla.
Las cuatro hojas son R, C, D de la primera copia y A de la segunda. -/
def plano (P : Perfil) (N : NucleoL) (x y : ℝ) :=
  let z := fun i => puntoHoja (fija i) x y
  ReinasMetas.Malla.lectura
    ((P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y)))
    (∑ i, ∑ j, N.J (z i) (z j)) (∑ i, N.J (z i) (z i))
    (cuatroAreas (perfilPot P 2) x y) (∑ i, potencial P N (z i))

theorem valorPlano (hN : nucleoFisicoJ P N) (p : PuntoV n) :
    centroPunto P N p = plano P N (medio p.1) (medio p.2) := by
  rw [localiza _ _ (Nat.zero_lt_of_lt p.1.isLt)]
  simp only [centro,muestraUnica hN p,potencialUnico hN p]
  rfl

def mediaPlana (P : Perfil) (N : NucleoL) (n : ℕ) :=
  promedioPlano (fun p : PuntoV n => plano P N (medio p.1) (medio p.2))

theorem usaPlano (hN : nucleoFisicoJ P N) (n : ℕ) :
    promedioPlano (centroPunto P N (n:=n)) = mediaPlana P N n := by
  unfold mediaPlana promedioPlano
  rw [show centroPunto P N (n:=n) = (fun p => plano P N (medio p.1) (medio p.2))
      from funext (valorPlano hN)]

def soporteReunido (P : Perfil) (N : NucleoL) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    promedioPlano (centroPunto P N (n:=n)) + discrepancia hn (prueba P N hn)
  else 0

def reunida (n : ℕ) :=
  (n:ℝ) * soporteReunido perfilIntegradoC nucleoIntegradoC n + segundaBase n

theorem aEscala :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, |limpia n - reunida n| ≤ K/n := by
  obtain ⟨K,hk,h⟩ := promedioFirmado fisicoIntegradoC
  refine ⟨K,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  rw [limpia,reunida,soporteReunido,dif_pos hn,ReinasDoble.Inversa.variacion,add_sub_add_right_eq_sub,
    ← mul_add,← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (he hn) hp.le).trans_eq (by field_simp; ring)

theorem pasos :
    Tendsto (fun n : ℕ => limpia n - reunida n) atTop (𝓝 0) := by
  obtain ⟨K,_,h⟩ := aEscala
  have hz : Tendsto (fun n : ℕ => K/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hz
  simpa only [Real.norm_eq_abs] using h

/-- Un único límite con la discrepancia de los dos campos ya reunida.
La respuesta cúbica de la segunda base no desaparece. -/
def objetivoMalla (n : ℕ) := 2*reunida n - reunida (2*n)

theorem despreciable :
    Tendsto (fun n : ℕ => doble n - objetivoMalla n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have h := (pasos.const_mul 2).sub (pasos.comp hd)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [ReinasDoble.Reduccion.identidad,objetivoMalla]
  simp only [Function.comp_apply]
  ring

theorem limiteIff (b : ℝ) :
    Tendsto (fun n : ℕ => reunida n - n*ReinasRefina.Cierre.principal) atTop (𝓝 b) ↔
      Tendsto objetivoMalla atTop (𝓝 b) := by
  have h : Tendsto (fun n : ℕ => (limpia n - n*ReinasRefina.Cierre.principal) - (reunida n - n*ReinasRefina.Cierre.principal))
      atTop (𝓝 0) := by simpa only [sub_sub_sub_cancel_right] using pasos
  rw [← mismaMeta h,ReinasDoble.Reduccion.empareja,and_iff_right ReinasRefina.Cierre.converge,mismaMeta despreciable]

theorem unicaPrueba (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto objetivoMalla atTop (𝓝 b) := by
  rw [unicoLimite hf hl]
  exact exists_congr fun _ => mismaMeta despreciable

theorem conValor (hf : FilaCuarta 3) (hl : LlegaTres 2) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (b+corrDos) ↔
      Tendsto objetivoMalla atTop (𝓝 b) :=
  (identifica hf hl b).trans (mismaMeta despreciable)

/-- Las tres sumas se toman en la misma pareja de mallas. -/
theorem juntaDos (hn : 0<n) (hd : 0<2*n) :
    let P := perfilIntegradoC
    let N := nucleoIntegradoC
    objetivoMalla n =
      2*(n:ℝ) * ((mediaPlana P N n - mediaPlana P N (2*n)) +
        (discrepancia hn (prueba P N hn) - discrepancia hd (prueba P N hd))) +
      (2*segundaBase n - segundaBase (2*n)) := by
  simp only [objetivoMalla,reunida,soporteReunido,dif_pos hn,dif_pos hd,Nat.cast_mul,
    Nat.cast_ofNat,usaPlano fisicoIntegradoC]
  ring

end
end ReinasFirmada.Doble
