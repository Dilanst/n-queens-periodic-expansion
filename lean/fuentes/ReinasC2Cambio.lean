import ReinasC2Cambio.Centro
import ReinasC2Radios

/-! Cierre de las dos identidades analíticas y aplicación al cubo físico. -/
namespace ReinasC2Cambio
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
open ReinasC2Paso ReinasCierreDos ReinasC2Avance
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700

open Topology ReinasC2Radios
variable {C σ : ℝ}

theorem identidades : ReinasC2Radios.Caras.Identidades := by
  intro C σ hC hσ ζ χ δ hζ hχ hδ
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  intro A M u v he hp
  exact Centro.cambio _ hs hζ hχ

theorem taylor : ReinasC2Radios.Caras.Origen :=
  Caras.deIdentidades identidades

theorem analitica : ReinasC2Radios.Cubo.Analitica :=
  Caras.analitica taylor

theorem cubo (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) →
      ∀ d : ℕ, let Z := activaMenor M (Oblicuas.legal D)
      (∀ Y ⊆ A, 0 < Z Y) ∧ precio A Prod.fst d (fun Y => Real.log (Z Y)) ≤ 2*(s:ℝ)+1 :=
  ReinasC2Radios.Cubo.cubo analitica hC hσ

theorem colaFisica (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) →
      ∀ d : ℕ, 2^(d+1) *
        |ReinasRealiza.Sitios.fisica M D A - ReinasC2Radios.Franja.saldo A D M d| ≤
        2*(s:ℝ)+1 := by
  obtain ⟨α₀,hα₀,h⟩ := cubo hC hσ
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα'
  filter_upwards [h α hα hα'] with s hs
  intro A M u v he D hD hd d
  exact ReinasC2Radios.Franja.cola hD d (M:=M) (hs he D hD hd d).2

theorem activada (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) →
      ReinasRecorte.Carga A (activaMenor M (Oblicuas.legal D)) s (2*(s:ℝ)+2) :=
  ReinasC2Radios.Cubo.activada analitica hC hσ

theorem franja (hf : ReinasC2Radios.Franja.Condicion) : ReinasRealiza.Puente.Condicion :=
  ReinasC2Radios.Franja.suficiente analitica hf

theorem llegada (hc : ReinasC2Radios.Comparacion) : LlegaTres 2 :=
  ReinasC2Radios.llegada taylor hc

theorem tasas (h₅ : ReinasC2Radios.PendienteB5) (hc : ReinasC2Radios.Comparacion) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasC2Radios.tasas h₅ taylor hc

theorem objetivo (h₅ : ReinasC2Radios.PendienteB5) (hc : ReinasC2Radios.Comparacion) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto ReinasC2Campo.Malla.residual atTop (𝓝 b) :=
  ReinasC2Radios.objetivo h₅ taylor hc

theorem segundo (h₅ : ReinasC2Radios.PendienteB5) (hf : ReinasC2Radios.Franja.Condicion)
    (hu : ReinasC2Radios.Bandas.MediaFirmada) : ObjetivoFinal :=
  ReinasC2Radios.segundo h₅ identidades hf hu

end
end ReinasC2Cambio
