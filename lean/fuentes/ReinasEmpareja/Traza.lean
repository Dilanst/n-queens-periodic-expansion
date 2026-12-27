import ReinasRamas
namespace ReinasEmpareja.Traza
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


open ReinasRamas
abbrev IdLinea := ReinasExtraccion.Linea

theorem corta {ι : Type} (S A E : Finset IdLinea) (t ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : IdLinea → IdLinea → ι → ℂ → ℂ) (h : 0 < N) :
    ciclosTraza S (tramosTorres A E t)
      (show GradosH (hPaq ρ N I Y) from fun _ _ q => q.1) N 1 1 =
    ∑ i ∈ S, ∑ j ∈ S, ∑ a ∈ I,
      (dTorres A E t i j : ℂ) * (((ρ:ℂ) / 2) * deriv (Y j i a) 0) := by
  rw [cortaCiclos _ _ _ N 1 1 h,sumaDeCiclos]
  simp only [sum_range_succ,sum_range_zero,zero_add,porGrados,sum_filter,traza,
    escalaPaq,unePaq,caminoProd,ReinasExtraccion.camino,cruzaPaq,sum_sigma,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  try simp only [pTorres,unePaq,sum_sigma,sum_range_succ,sum_range_zero,zero_add]
  simp [pTorres,unePaq,sum_sigma,sum_range_succ,leeTraza,gradosTraza,leeCamino,tramosTorres,longitud,atomoPaq,escalaPaq,eTorres,
    hPaq,jetsPaq,Finset.sum_product]
  rw [if_pos h,← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [ReinasCorrespondencia.escalon,jetSig,jetCero,dslope_same,pow_one]
  ring
end
end ReinasEmpareja.Traza
