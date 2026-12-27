import ReinasRamas
namespace ReinasEmpareja.Axial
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

theorem unica {E : Finset ℕ} (hk : E.card ≤ 1) {i j : ℕ} (hi : i ∈ E)
    (hj : j ∈ E) : j = i :=
  card_le_one.mp hk j hj i hi

def parte (n : ℕ) (L : Finset ℕ) (i : ℕ) (d : IdLinea → ℝ)
    (I : Atomos) (x : Finset ℕ → ℂ → ℂ) (ρ : ℝ) :=
  ∑ j ∈ L, ∑ a ∈ I, (d (nombre n j) : ℂ) *
    (((ρ:ℂ)/2) * deriv (columnasGram (columna n) x (nombre n j) (nombre n i) a) 0)

theorem axial {i : ℕ} (hi : i ∈ R)
    (hC : C ⊆ L) (hRC : Disjoint R C)
    (hE : ∀ a ∈ fibrasFila U L, (a ∩ R).card = (a ∩ C).card ∧ (a ∩ R).card ≤ 1)
    {x : Finset ℕ → ℂ → ℂ}
    (hm : (∑ a ∈ fibrasFila U L, if i ∈ a then dx x 0 a else 0) = 0)
    (n : ℕ) (ρ t : ℝ) :
    parte n L i (filaT (soporte n R) (soporte n C) t) (fibrasFila U L) x ρ = 0 := by
  let c := ((-(1/(4*t)):ℝ):ℂ) * ((ρ:ℂ)/2)
  have gram (j : ℕ) (a : Finset ℕ) :
      columnasGram (columna n) x (nombre n j) (nombre n i) a =
      (fun z => if nombre n j = nombre n i then 0 else columna n a (nombre n j) * x a z * columna n a (nombre n i)) := rfl
  have cero : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
  unfold parte
  refine Eq.trans ?_ ((congrArg (fun v => c * v) hm).trans (mul_zero c))
  dsimp only
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hinj (a b : ℕ) : nombre n a = nombre n b ↔ a = b := (inyectivo n).eq_iff
  by_cases hi' : i ∈ a
  · rw [if_pos hi']
    have hev := hE a ha
    have hx : 0 < (a ∩ R).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi',hi⟩⟩
    have hx' : (a ∩ C).card = 1 := by omega
    have hpair : ∑ j ∈ L, (if j ∈ a ∩ C then c * dx x 0 a else (0:ℂ)) = c * dx x 0 a := by
      have hf : L.filter (fun j => j ∈ a ∩ C) = a ∩ C := by
        ext j
        rw [mem_filter,and_iff_right_of_imp (fun h => hC (mem_inter.mp h).2)]
      rw [← sum_filter,hf,sum_const,hx',one_smul]
    refine Eq.trans ?_ hpair
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · subst j
      simp [gram,cero,disjoint_left.mp hRC hi]
    by_cases hj : j ∈ a
    · have hR : j ∉ R := fun h => hij (unica hev.2 (mem_inter.mpr ⟨hi',hi⟩)
        (mem_inter.mpr ⟨hj,h⟩))
      by_cases hc : j ∈ C <;>
        simp [filaT,ReinasMetas.Exterior.pertenece,hR,hc,gram,cero,hinj,hij,ReinasMetas.Exterior.leeColumna,hj,hi',dx,c,mul_assoc]
    · simp [gram,cero,hinj,hij,ReinasMetas.Exterior.leeColumna,hj]
  · simp [hi',gram,cero,hinj,ReinasMetas.Exterior.leeColumna,ite_self]

theorem trazaFisica (Y : DatosRama n s J p b B K r D L R C w) (ρ t : ℝ) :
    (∑ i ∈ soporte n L, ∑ j ∈ soporte n L, ∑ a ∈ fibrasFila (catalogo n D) L,
      (dTorres (soporte n R) (soporte n C) t i j : ℂ) *
      (((ρ:ℂ)/2) * deriv (columnasGram (columna n) (viva L Y.x) j i a) 0)) = 0 := by
  unfold soporte
  rw [sum_image (inyectivo n).injOn]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_image (inyectivo n).injOn]
  change parte n L i (dTorres (soporte n R) (soporte n C) t (nombre n i))
    (fibrasFila (catalogo n D) L) (viva L Y.x) ρ = 0
  by_cases hr : i ∈ R
  · have he : dTorres (soporte n R) (soporte n C) t (nombre n i) =
        filaT (soporte n R) (soporte n C) t := by
      funext j; simp [dTorres,ReinasMetas.Exterior.pertenece,hr]
    rw [he]
    exact axial hr Y.H.cols Y.H.separa Y.H.ejes (Margenes.derivada Y hi) n ρ t
  by_cases hc : i ∈ C
  · have he : dTorres (soporte n R) (soporte n C) t (nombre n i) =
        filaT (soporte n C) (soporte n R) t := by
      funext j; simp [dTorres,ReinasMetas.Exterior.pertenece,hr,hc]
    rw [he]
    refine axial hc Y.H.filas Y.H.separa.symm ?_ (Margenes.derivada Y hi) n ρ t
    intro a ha
    obtain ⟨heq,hle⟩ := Y.H.ejes a ha
    exact ⟨heq.symm,heq ▸ hle⟩
  simp [parte,dTorres,ReinasMetas.Exterior.pertenece,hr,hc]

end
end ReinasEmpareja.Axial
