import ReinasDoble.Raiz
import ReinasDoble.Fijos
import ReinasDoble.BordeGamma
import ReinasDoble.Tubo


namespace ReinasDoble.Reduccion
open MeasureTheory
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasDoble.Inversa
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


/-- Fórmula firmada de la observación. Las dos integrales se restan antes de tomar
normas, manteniendo las masas de la segunda respuesta en ambas mallas. -/
theorem observacion {n : ℕ} (hn : 0 < n) (hd : 0 < 2*n) :
    let f := funcionPrueba perfilIntegradoC nucleoIntegradoC hn
    let g := funcionPrueba perfilIntegradoC nucleoIntegradoC hd
    doble n = 2*(n:ℝ)*(media n - media (2*n)) +
      (2*(n:ℝ)*(∫ z, (f z - g z) ∂tab) - 2*(∑ i : Etiqueta n hn, f (lineaFis i)) +
        ∑ i : Etiqueta (2*n) hd, g (lineaFis i)) +
      (2*segundaBase n - segundaBase (2*n)) := by
  simp only [doble,dobleLineal,media,duplicaVariacion fisicoIntegradoC hn hd]

/-- La estabilización sólo se pide para cada factor fijo. El umbral puede
depender del factor y no se exige una tasa para esa estabilización. -/
theorem porFactores (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Fijos.Estable media ∧ ∃ b : ℝ, Tendsto doble atTop (𝓝 b) := by
  constructor
  · intro y
    obtain ⟨⟨_,h⟩,hb⟩ := (criterio hf hl).mp y
    exact ⟨Fijos.deLimite h,hb⟩
  · rintro ⟨h,b,hb⟩
    have ht := Fijos.transfiere h suprime
    have hd : Tendsto (fun n : ℕ => 2*limpia n - limpia (2*n)) atTop (𝓝 b) := by
      apply hb.congr'
      exact Eventually.of_forall identidad
    obtain ⟨a,ha⟩ := Fijos.afina ht hd
    exact (sinCanonico hf hl).mpr ⟨b,(Empalme.defectoIff limpia b).mpr ⟨a,ha⟩⟩

theorem segundoPorFactores (hf : FilaCuarta 3) (hl : LlegaTres 2)
    (h : Fijos.Estable media) {b : ℝ} (hb : Tendsto doble atTop (𝓝 b)) :
    ∃ a, Tendsto media atTop (𝓝 a) ∧ ConcluyeDos predictorFis (a+corrUno) (b+corrDos) := by
  have hd : Tendsto (fun n : ℕ => 2*limpia n - limpia (2*n)) atTop (𝓝 b) :=
    hb.congr' (Eventually.of_forall identidad)
  obtain ⟨a,ha⟩ := Fijos.afina (Fijos.transfiere h suprime) hd
  have t := (empareja a b).mp ha
  exact ⟨a,t.1,(coeficientes hf hl a b).mpr t⟩

end
end ReinasDoble.Reduccion
