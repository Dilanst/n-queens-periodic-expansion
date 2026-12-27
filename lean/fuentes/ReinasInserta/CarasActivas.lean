import ReinasInserta.Caras
import ReinasInserta.ActivaCorte
import Mathlib.Data.Complex.ExponentialBounds

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


def potencia (K : ℕ) (η R : ℝ) : ℝ := ((K:ℝ)+3)*Real.log (8/η)/Real.log R
def decae (b η : ℝ) := (Real.log 2 - 1/2)*η*b

theorem decae_pos {b η : ℝ} (hb : 0 < b) (he : 0 < η) : 0 < decae b η :=
  mul_pos (mul_pos (by linarith [Real.log_two_gt_d9]) he) hb

theorem potencia_nn {η R : ℝ} (he : 0 < η) (he' : η ≤ 1) (hr : 1 < R) (K : ℕ) :
    0 ≤ potencia K η R :=
  div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg
    ((le_div_iff₀ he).mpr (by linarith)))) (Real.log_nonneg hr.le)

/-- Activación en m filas. El cero del logaritmo en Lean exige pedir
positividad explícita en la cara total. Las caras cortas la deducen. -/
def DatosLlegada (n m J p : ℕ) (B lam η R Z V : ℝ) : Prop :=
  ∃ F P : Finset (Fin m) → ℝ, F univ = Z ∧ P univ = V ∧ 0 < Z ∧
    (∀ Y, |Real.log (F Y) - P Y| ≤ caja B * (n:ℝ)^2) ∧
    (∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η * m →
      CaraInserta n J p B (caja B * pesoOrden n J lam) Y.card (F Y) (P Y)) ∧
    ∀ v : ℂ, ‖v‖ ≤ R →
      ‖mediaActiva univ (fun Y => Real.log (F Y) - P Y) (v/(2-v))‖ ≤ caja B*(n:ℝ)^2

theorem encierraLlegada {n m J p : ℕ} {b B lam η R Z V : ℝ}
    (hn : 0 < n) (hm : m ≤ n) (hb : 0 < b) (hm' : b*(n:ℝ) ≤ m)
    (he : 0 < η) (he' : η ≤ 1) (hr : 1 < R) (hr' : R < 2)
    (hB : 0 ≤ B) (ha : caja B*pesoOrden n J (tasa p) ≤ 1/2)
    (h : DatosLlegada n m J p B lam η R Z V) (K : ℕ) :
    Encierra Z V ((2*(8/η)+1)*caja B *
      costeLlegada K J n lam (tasa p) (potencia K η R) (decae b η)) := by
  obtain ⟨F,P,hF,hP,hZ,hg,hc,hv⟩ := h
  have hC := caja_pos hB
  have hD : 0 ≤ 2*caja B * precioPequeno n J lam (tasa p) := by
    unfold precioPequeno pesoOrden
    positivity
  have hi := activaOrden (E := fun Y => Real.log (F Y) - P Y)
    (S := univ) (B := caja B*(n:ℝ)^2) he he' hr hr' (by positivity) hD
    (fun Y _ => hg Y) (by
      intro Y _ hy
      have hu : Y.card ≤ n := (show Y.card ≤ m by simpa using card_le_univ Y).trans hm
      exact (caraPequena hC hu ha (aCara hn hB (hc Y (by simpa using hy)))).2) hv K hn
  simp only [hF,hP,card_univ,Fintype.card_fin] at hi
  apply encierraIff.mpr
  refine ⟨hZ, hi.trans ?_⟩
  have heq : -((Real.log 2-1/2)*η)*(m:ℝ) ≤ -(decae b η)*(n:ℝ) := by
    unfold decae
    have hu := mul_le_mul_of_nonneg_left hm'
      (mul_nonneg (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9]) he.le)
    linarith only [hu]
  apply le_trans _ (presupuestoComun (decae_pos hb he) hC (by positivity) hn)
  unfold potencia
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heq) (by positivity))) (by positivity)) le_rfl

def Interiores : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        DatosLlegada n (n-parada b n) J p B lam η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)

theorem llegaDeDatos (ho : Interiores) : LlegaTres 2 := by
  intro M hM
  obtain ⟨α₀,hα₀,hh⟩ := ho M hM
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hl,he,he',hr,hr',h⟩ := hh α hα hα' b hb hb'
  obtain ⟨J,hJ⟩ := escogeJ 2 (potencia 2 η R) hl (tasa_pos p) one_pos
  apply cambiaCorte (i:=J) (j:=2) (cola hb hb' hJ.1)
  obtain ⟨r,h0,hh0⟩ := h J hJ.1
  refine ⟨r,h0,fun ρ hρ hρ' hs => ?_⟩
  obtain ⟨m₀,hh1⟩ := hh0 ρ hρ hρ' hs
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨B,hB,N,hN⟩ := hh1 m hm
  obtain ⟨L,N',hL,hN'⟩ := cotaCosteLlegada hJ (decae_pos hb he)
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨K,hK⟩ := exists_nat_gt (2*caja B)
  have hC := caja_pos hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨(2*(8/η)+1)*caja B*L, by positivity, N+N'+N₀+K, ?_⟩
  intro n hn hp π z hz hd hc ha
  have hu : b*(n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) :=
    (hN₀ n (by omega) hp).2.2 (parada b n) le_rfl
  have hsmall : caja B * pesoOrden n J (tasa p) ≤ 1/2 := by
    have hσ := potencia_nn he he' hr 2
    have hv := hJ.2.2.2.1
    norm_num at hv
    have hKn : 2*caja B ≤ n := hK.le.trans (by exact_mod_cast (show K ≤ n by omega))
    unfold pesoOrden
    refine (mul_le_mul_of_nonneg_left (bajaPotencia n 1 hp ?_) hC).trans ?_
    · push_cast; linarith only [hv,hσ]
    rw [pow_one, ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [hKn]
  have hi := encierraLlegada hp (Nat.sub_le n (parada b n)) hb hu he he' hr hr' hB hsmall
    (hN n (by omega) hp π z hz hd hc ha) 2
  obtain ⟨hz',hE⟩ := encierraIff.mp hi
  apply encierraIff.mpr
  refine ⟨hz',hE.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hN' n (by omega) hp)
    (by positivity : 0 ≤ (2*(8/η)+1)*caja B)).trans_eq (by rw [← mul_div_assoc])

/-- Se reutiliza el mismo fondo de torres c en todas las activaciones.
G es el logaritmo relativo por sitios y F el potencial relativo.
La norma de las diferencias de G se pide una sola vez por máscara. -/
def DatosSitios (n m J p : ℕ) (B lam η R Z V : ℝ) : Prop :=
  ∃ (κ : Type) (A : Finset κ) (r : κ → Fin m) (G : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (c U C : ℝ),
    Z = Real.exp (c + G A) ∧ V = c + (F univ 1).re ∧
    R^2 ≤ 4/3 ∧ 0 ≤ C ∧ U + 24*C ≤ caja B*(n:ℝ)^2 ∧
    (∑ W ∈ A.powerset, (2:ℝ)^W.card * |diferenciaActiva G W|) ≤ U ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (Metric.closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C) ∧
    (∀ a, gradoActivo univ (fun Y => coefActivo (F Y) a) a) ∧
    ∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
      CaraInserta n J p B (caja B*pesoOrden n J lam) Y.card
        (Real.exp (c + porFilas A r G Y)) (c + (F Y 1).re)

theorem datosDeSitios {n m J p : ℕ} {B lam η R Z V : ℝ}
    (h : DatosSitios n m J p B lam η R Z V) : DatosLlegada n m J p B lam η R Z V := by
  obtain ⟨κ,A,r,G,F,c,U,C,hZ,hV,hR,hC,hc,hg,hd,hf,ha,hch⟩ := h
  obtain ⟨h₁,h₂⟩ := errorHolomorfo (F:=F) (S:=univ) (r:=r)
    hR hC (fun _ _ => mem_univ _) hg (fun Y _ => hd Y) (fun Y _ => hf Y) ha
  refine ⟨fun Y => Real.exp (c + porFilas A r G Y),fun Y => c+(F Y 1).re,?_,hV.symm,
    by rw [hZ]; exact Real.exp_pos _,?_,hch,?_⟩
  · simpa [porFilas] using hZ.symm
  · intro Y
    rw [Real.log_exp,add_sub_add_left_eq_sub]
    exact (h₁ Y (subset_univ _)).trans hc
  · intro v hv
    simpa only [Real.log_exp,add_sub_add_left_eq_sub] using (h₂ v hv).trans hc

def InterioresSitios : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        DatosSitios n (n-parada b n) J p B lam η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)


theorem interioresDeSitios (h : InterioresSitios) : Interiores := by
  intro M hM
  obtain ⟨a,ha,h₀⟩ := h M hM
  refine ⟨a,ha,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hl,he,he',hr,hr',h₁⟩ := h₀ α hα hα' b hb hb'
  refine ⟨p,lam,η,R,hl,he,he',hr,hr',?_⟩
  intro J hJ
  obtain ⟨r,hr,h₂⟩ := h₁ J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hs
  obtain ⟨m₀,h₃⟩ := h₂ ρ hρ hρ' hs
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨B,hB,N,hN⟩ := h₃ m hm
  exact ⟨B,hB,N,fun n hn hp π z hz hd hc ha => datosDeSitios (hN n hn hp π z hz hd hc ha)⟩

end
end ReinasInserta
