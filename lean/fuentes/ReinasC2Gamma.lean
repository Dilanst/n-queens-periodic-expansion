import ReinasC2Gamma.Carta
import ReinasC2Gamma.Diagonal
import ReinasC2Gamma.Raiz

/-! En la rama se conserva la cancelación después de sumar por átomos.
En la llegada se usa una sola carta por máscara. -/
namespace ReinasC2Gamma
open ReinasEnlace
open ReinasCoste (sumasFinitas)
open ReinasEmpareja ReinasNexos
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
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option maxRecDepth 1200
open ReinasCierreDos.Borde (bajoU bajoV)

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem sinInserciones (g : ℕ) :
    ReinasC2Avance.Interior.una Y 0 g =
      ReinasC2Avance.Interior.inicial R (ReinasC2Avance.Interior.marca R) (g+1) g :=
  (ReinasC2Avance.Interior.estabiliza Y 0 g (ReinasC2Avance.Interior.marca R) 0
    (Nat.zero_lt_succ 0) g le_rfl).trans
    (ReinasC2Avance.Interior.base Y (ReinasC2Avance.Interior.marca R) (g+1) g
      (Nat.lt_succ_self g)).symm

/-- Se permite compensación a lo largo de la suma completa. -/
def Balanceado : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ g ≤ G, ¬ bajoV 0 g →
    ReinasC2Avance.Interior.inicial R (ReinasC2Avance.Interior.marca R) (g+1) g = ReinasC2Paso.Ensamble.marcadas Y 0 g) ∧
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g →
    Raiz.evalua Y a g (Raiz.fuenteU Y - Raiz.redU Y a g) = 0) ∧
  (∀ a < N, ∀ g ≤ G, ¬ bajoV (a+1) g →
    Raiz.evalua Y a g (Raiz.fuenteV Y - Raiz.redV Y a g) = 0)

theorem criterio : ReinasC2Avance.Interior.Cruce Y ↔ Balanceado Y := by
  have dif (a g : ℕ) (X Y' : Raiz.Respuesta) :
      Raiz.evalua Y a g (X - Y') = 0 ↔ Raiz.evalua Y a g X = Raiz.evalua Y a g Y' := by
    rw [map_sub,sub_eq_zero]
  constructor
  · rintro ⟨hu,hv⟩
    refine ⟨fun g h hg => (sinInserciones Y g).symm.trans (hv 0 (Nat.zero_le _) g h hg),?_,?_⟩
    · intro a ha g h hg
      apply (dif _ _ _ _).mpr
      exact (Raiz.componenteU Y a g).symm.trans
        ((sub_eq_iff_eq_add.mp (hu a ha g h hg)).trans (Raiz.ordinaria Y a g ha hg))
    · intro a ha g h hg
      apply (dif _ _ _ _).mpr
      exact (Raiz.componenteV Y a g).symm.trans
        ((congrArg (fun z : ℂ => ((a:ℂ)+1)*z) (hv (a+1) ha g h hg)).trans (Raiz.marcada Y a g ha hg))
  · rintro ⟨h₀,hu,hv⟩
    constructor
    · intro a ha g h hg
      exact sub_eq_iff_eq_add.mpr ((Raiz.componenteU Y a g).trans
        (((dif _ _ _ _).mp (hu a ha g h hg)).trans (Raiz.ordinaria Y a g ha hg).symm))
    · intro a ha g h hg
      cases a with
      | zero => exact (sinInserciones Y g).trans (h₀ g h hg)
      | succ a =>
        have hlt : a < ordenInsercion J n := ha
        exact mul_left_cancel₀ (show (a:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero a)
          ((Raiz.componenteV Y a g).trans
           (((dif _ _ _ _).mp (hv a hlt g h hg)).trans (Raiz.marcada Y a g hlt hg).symm))


def PendienteB5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Balanceado Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, Balanceado (Z.hija d hd)

theorem ramas : ReinasC2Avance.PendienteB5 ↔ PendienteB5 := by
  simp only [ReinasC2Avance.PendienteB5,PendienteB5,criterio]

theorem b5 : ReinasFisica.Cierre.B5 ↔ PendienteB5 := ReinasC2Avance.b5.trans ramas

theorem tasas (h5 : PendienteB5) (h6 : ReinasC2Gamma.Puente.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasC2Avance.tasas (ramas.mpr h5) (ReinasC2Gamma.Puente.transfiere h6)

theorem objetivo (h5 : PendienteB5) (h6 : ReinasC2Gamma.Puente.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto Diagonal.pendiente atTop (𝓝 b) :=
  (ReinasC2Avance.objetivo (ramas.mpr h5) (ReinasC2Gamma.Puente.transfiere h6)).trans Diagonal.reduce

def Acumula (b : ℝ) := ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
  Tendsto (Diagonal.pendiente ∘ φ) atTop (𝓝 b)

theorem traslada {a b : ℝ} (ha : Tendsto Diagonal.diagonales atTop (𝓝 a))
    (hb : ReinasC2Avance.Acumula b) : Acumula (b+a/4) := by
  obtain ⟨φ,hφ,h⟩ := hb
  refine ⟨φ,hφ,(h.add ((ha.comp hφ).div_const 4)).congr' ?_⟩
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with i hi
  change ReinasC2Avance.Traza.pendiente (φ i) + Diagonal.diagonales (φ i) / 4 = Diagonal.pendiente (φ i)
  rw [Diagonal.quitaDiagonales hi,sub_add_cancel]

theorem existe : ∃ b, Acumula b := by
  obtain ⟨a,_,ha,_⟩ := Diagonal.limiteDiagonales
  obtain ⟨b,hb⟩ := ReinasC2Avance.existe
  exact ⟨_,traslada ha hb⟩

theorem unico (h5 : PendienteB5) (h6 : ReinasC2Gamma.Puente.Pendiente) :
    ObjetivoFinal ↔ ∀ a b, Acumula a → Acumula b → a = b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (objetivo h5 h6).mp h
    rintro i j ⟨φ,hφ,hi⟩ ⟨ψ,hψ,hj⟩
    exact (tendsto_nhds_unique hi (hb.comp hφ)).trans (tendsto_nhds_unique (hb.comp hψ) hj)
  intro hu
  obtain ⟨a,_,ha,_⟩ := Diagonal.limiteDiagonales
  apply (ReinasC2Avance.unico (ramas.mpr h5) (ReinasC2Gamma.Puente.transfiere h6)).mpr
  intro i j hi hj
  exact add_right_cancel (hu _ _ (traslada ha hi) (traslada ha hj))

end
end ReinasC2Gamma





