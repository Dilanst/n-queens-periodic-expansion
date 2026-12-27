import ReinasC2Campo.Marca
import ReinasC2Campo.Malla
import ReinasC2Campo.Empalme

/-! Transferencia de orden dos y límite del contacto con tres trazas.
Se conserva la marca de ciclo y se elige una sola carta por máscara. -/
namespace ReinasC2Campo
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

def PendienteB5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Marca.Componentes (gradoAux (ordenInsercion J n) J) ∧
      (∃ x y, Marca.Firmadas Z.padre x y) ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, ∃ x y, Marca.Firmadas (Z.hija d hd) x y

theorem ramas (h : PendienteB5) : ReinasC2Gamma.PendienteB5 := by
  intro n t j J p b B K A r L hJ hb hb' hK hA hB hs hsize hpes Z hz
  obtain ⟨hc,⟨x,y,hf⟩,hh⟩ := h hJ hb hb' hK hA hB hs hsize hpes Z hz
  refine ⟨Marca.balanceado Z.padre hc hf,?_⟩
  intro d hd
  obtain ⟨x,y,he⟩ := hh d hd
  exact Marca.balanceado (Z.hija d hd) hc he

theorem b5 (h5 : PendienteB5) : ReinasFisica.Cierre.B5 := ReinasC2Gamma.b5.mpr (ramas h5)

theorem tasas (h5 : PendienteB5) (h6 : ReinasC2Campo.Empalme.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasC2Avance.tasas (ReinasC2Gamma.ramas.mpr (ramas h5)) (ReinasC2Campo.Empalme.transfiere h6)

theorem objetivo (h5 : PendienteB5) (h6 : ReinasC2Campo.Empalme.Pendiente) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) :=
  (((ReinasC2Avance.objetivo (ReinasC2Gamma.ramas.mpr (ramas h5))
      (ReinasC2Campo.Empalme.transfiere h6)).trans ReinasC2Gamma.Diagonal.reduce).trans
      ReinasC2Campo.Malla.reduce).trans ReinasC2Campo.Malla.reduceD

def Acumula (b : ℝ) := ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
  Tendsto (ReinasC2Campo.Malla.residual ∘ φ) atTop (𝓝 b)

theorem traslada {a d b : ℝ}
    (ha : Tendsto ReinasC2Gamma.Diagonal.enlaceSolo atTop (𝓝 a))
    (hd : Tendsto ReinasC2Campo.Malla.trazaD atTop (𝓝 d))
    (hb : ReinasC2Gamma.Acumula b) : Acumula (b+a/4+d/4) := by
  obtain ⟨φ,hφ,h⟩ := hb
  refine ⟨φ,hφ,((h.add ((ha.comp hφ).div_const 4)).add ((hd.comp hφ).div_const 4)).congr' ?_⟩
  filter_upwards with i
  change ReinasC2Gamma.Diagonal.pendiente (φ i) + ReinasC2Gamma.Diagonal.enlaceSolo (φ i) / 4 +
    ReinasC2Campo.Malla.trazaD (φ i) / 4 = ReinasC2Campo.Malla.residual (φ i)
  rw [ReinasC2Campo.Malla.quitaEnlace,sub_add_cancel,ReinasC2Campo.Malla.quitaD,sub_add_cancel]

theorem existe : ∃ b, Acumula b := by
  obtain ⟨a,_,ha,_⟩ := ReinasC2Campo.Malla.limiteEnlace
  obtain ⟨d,_,hd,_⟩ := ReinasC2Campo.Malla.limiteTrazaD
  obtain ⟨b,hb⟩ := ReinasC2Gamma.existe
  exact ⟨_,traslada ha hd hb⟩

theorem unico (h5 : PendienteB5) (h6 : ReinasC2Campo.Empalme.Pendiente) :
    ObjetivoFinal ↔ ∀ a b, Acumula a → Acumula b → a = b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (objetivo h5 h6).mp h
    rintro i j ⟨φ,hφ,hi⟩ ⟨ψ,hψ,hj⟩
    exact (tendsto_nhds_unique hi (hb.comp hφ)).trans (tendsto_nhds_unique (hb.comp hψ) hj)
  intro hu
  obtain ⟨a,_,ha,_⟩ := ReinasC2Campo.Malla.limiteEnlace
  obtain ⟨d,_,hd,_⟩ := ReinasC2Campo.Malla.limiteTrazaD
  obtain ⟨t,_,ht,_⟩ := ReinasC2Gamma.Diagonal.limiteDiagonales
  apply (ReinasC2Avance.unico (ReinasC2Gamma.ramas.mpr (ramas h5))
    (ReinasC2Campo.Empalme.transfiere h6)).mpr
  intro i j hi hj
  exact add_right_cancel (add_right_cancel (add_right_cancel
    (hu _ _ (traslada ha hd (ReinasC2Gamma.traslada ht hi)) (traslada ha hd (ReinasC2Gamma.traslada ht hj)))))

end
end ReinasC2Campo
