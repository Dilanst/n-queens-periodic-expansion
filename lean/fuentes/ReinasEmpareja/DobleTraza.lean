import ReinasEmpareja.Traza
namespace ReinasEmpareja.DobleTraza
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


open ReinasRamas
abbrev IdLinea := ReinasExtraccion.Linea

variable {ι : Type} (S A E : Finset IdLinea) (t ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : IdLinea → IdLinea → ι → ℂ → ℂ)

theorem lineal (h : 2 ≤ N) :
    porGrados (traza S (pTorres A E t) (hPaq ρ N I Y) 0)
      (leeTraza S (tramosTorres A E t)
        (show GradosH (hPaq ρ N I Y) from fun _ _ q => q.1) 0) 2 1 =
    ∑ i ∈ S, ∑ j ∈ S, ∑ a ∈ I,
      (dTorres A E t i j : ℂ) * (((ρ:ℂ)^2 / 2) * jet (Y j i a) 2) := by
  simp only [porGrados,sum_filter,traza,escalaPaq,unePaq,caminoProd,
    ReinasExtraccion.camino,cruzaPaq,sum_sigma,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e (l : ℕ) : 1+l = 2 ↔ l = 1 := by omega
  have h' : 1 < N := h
  simp only [pTorres,unePaq,sum_sigma,sum_range_succ,sum_range_zero,zero_add]
  simp [pTorres,unePaq,sum_sigma,sum_range_succ,leeTraza,gradosTraza,leeCamino,
    tramosTorres,longitud,atomoPaq,escalaPaq,eTorres,hPaq,jetsPaq,sum_product,e,h']
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [ReinasCorrespondencia.escalon]
  ring

def H (i j : IdLinea) : ℂ := ∑ a ∈ I, deriv (Y i j a) 0

theorem dos (h : 2 ≤ N) :
    porGrados (traza S (pTorres A E t) (hPaq ρ N I Y) 1)
      (leeTraza S (tramosTorres A E t)
        (show GradosH (hPaq ρ N I Y) from fun _ _ q => q.1) 1) 2 1 =
    -((ρ:ℂ)^2/2) * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
      (dTorres A E t i j : ℂ) * H I Y j k * H I Y k i) := by
  have h' : 0 < N := by omega
  have e (l r : ℕ) : 2+l+r = 2 ↔ l = 0 ∧ r = 0 := by omega
  have e' (l r : ℕ) : 1+1+l+r = 2 ↔ l = 0 ∧ r = 0 := by omega
  simp only [porGrados,sum_filter,traza,escalaPaq,unePaq,caminoProd,
    ReinasExtraccion.camino,cruzaPaq,sum_sigma,sum_product]
  simp only [pTorres,unePaq,sum_sigma,sum_range_succ,sum_range_zero,zero_add]
  simp [pTorres,unePaq,sum_sigma,sum_range_succ,leeTraza,gradosTraza,leeCamino,
    tramosTorres,longitud,atomoPaq,escalaPaq,eTorres,hPaq,jetsPaq,sum_product,
    ReinasCorrespondencia.prolonga,Finset.range_succ,filter_insert,e,e',h',
    ite_mul,mul_ite,ite_and]

  let F (i j k : IdLinea) := -((ρ:ℂ)^2/4) *
    ((dTorres A E t i j:ℂ) * H I Y j k * H I Y k i)
  have g0 : (({0}:Finset ℕ).filter fun l => l = 1) = ∅ := by decide
  have g1 : (({0}:Finset ℕ).filter fun l => ¬l = 1) = {0} := by decide
  have g (i j k w : IdLinea) :
      (-(if i = w then
          (∑ a ∈ I, ∑ b ∈ I, ((1+1:ℂ)⁻¹ * 2⁻¹) *
            (ReinasCorrespondencia.escalon ρ (Y w k a) 0 * (dTorres A E t k j:ℂ) *
             ReinasCorrespondencia.escalon ρ (Y j i b) 0)) else 0)
       + if k = j then
          -(∑ a ∈ I, ∑ b ∈ I, ((1+1:ℂ)⁻¹ * 2⁻¹) *
            ((dTorres A E t i w:ℂ) * ReinasCorrespondencia.escalon ρ (Y w k a) 0 *
             ReinasCorrespondencia.escalon ρ (Y j i b) 0)) else 0) =
        (if i = w then F k j w else 0) + (if k = j then F i w k else 0) := by
    congr 1
    · by_cases hi : i = w
      · subst w
        rw [if_pos rfl,if_pos rfl]
        unfold F H
        rw [mul_assoc (dTorres A E t k j:ℂ),mul_comm (∑ a ∈ I, deriv (Y j i a) 0),
          sum_mul]
        simp only [mul_sum,← sum_neg_distrib]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp only [ReinasCorrespondencia.escalon,pow_one,jetSig,jetCero,dslope_same]
        ring
      simp [hi]
    · by_cases hk : k = j
      · subst j
        rw [if_pos rfl,if_pos rfl]
        unfold F H
        rw [mul_assoc (dTorres A E t i w:ℂ),sum_mul]
        simp only [mul_sum,← sum_neg_distrib]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp only [ReinasCorrespondencia.escalon,pow_one,jetSig,jetCero,dslope_same]
        ring
      simp [hk]
  simp only [g0,g1,card_singleton,eq_self,if_true,g,sum_add_distrib]
  have hA : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ w ∈ S,
      if i = w then F k j w else 0) = ∑ k ∈ S, ∑ j ∈ S, ∑ i ∈ S, F k j i := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F k j i := by
        refine sum_congr rfl fun i hi => ?_
        simp [hi]
      _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, F k j i := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  have hB : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ w ∈ S,
      if k = j then F i w k else 0) = ∑ i ∈ S, ∑ w ∈ S, ∑ k ∈ S, F i w k := by
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    simp [hj]
  rw [hA,hB]
  unfold F
  simp only [← mul_sum]
  ring

end
end ReinasEmpareja.DobleTraza
