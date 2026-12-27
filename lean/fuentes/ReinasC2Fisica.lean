import ReinasC2Fisica.Empalme
import ReinasC2Fisica.Sitio
import ReinasC2Fisica.Reserva
import ReinasC2Fisica.Fondo
import ReinasC2Fisica.Germen
import ReinasC2Fisica.Disco

/-! Artículo 6, transferencia física del segundo coeficiente. -/
namespace ReinasC2Fisica.Ancla
open Finset Metric Filter ReinasDiscos.Ancla ReinasEtiquetas ReinasCatalogo
open ReinasCatalogo.Masa ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasComponentes.Llegada ReinasFibras.Hoja ReinasRamas.Capas
open ReinasOperador (Recorte costeIns insercionLocal)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 2600

variable {lam : ℝ} {d : ℕ} {A : ℝ}

theorem wick : IdentidadWick := by
  intro s D hf hc q _
  exact germenFisico D hf hc q

theorem discoFisico (e : Escala lam) (hd : 2 ≤ e.R^d) :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ,
      Clase D e.C e.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      GammaDisco D e.E E₀ :=
  control nucleo wick e hd

theorem hojaFisica (a : Escala lam) (J : ℕ) (hA : 0 ≤ A)
    (hAK : constanteRecorte a.c A J ≤ tope a J)
    (hK : techo a.C a.E a.ρ + 1 + a.W ≤ tope a J)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Atomos} {w : Finset ℕ → ℝ} {L : Finset ℕ}
      (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ) (f g : Fin s → ℝ) (q V : ℝ),
    a.c * (n:ℝ) ≤ s → Clase D a.C a.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
    (∀ i j, H.entrada i j = f i * g j * D i j) →
    (∏ v ∈ H.V, w {v}) * ((∏ i, f i) * ∏ j, g j) = Real.exp q →
    ∀ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) → P 0 = 0 →
    P 1 = ((V-q-logUnif s : ℝ):ℂ) →
    (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) →
    Recorte (ordenInsercion J n) J A s (fun i =>
      ‖coefGermen (desfase (polDisco D) P) i‖ * (2*a.r)^(i+1)) →
    ReinasRamas.Llegada.Corta a d n J U w L V :=
  anclada nucleo wick a J hA hAK hK hC hd

end
end ReinasC2Fisica.Ancla

namespace ReinasC2Fisica
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000



theorem finFisico : Cara.FinDisponible := by
  intro n s R G A Y C σ M u v D T hR hG he hy ht
  exact Cara.finIff hR hG he hy ht

theorem alTablero (ha : Llegada) : ReinasC2Cierre.Llegada := transfiere finFisico ha

open Topology ReinasC2Articulo ReinasPuente ReinasPaso ReinasAnaliticas ReinasMomentos

theorem segundo (hi : condicion) (ha : Llegada) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos predictorCanonico (ReinasC2Cierre.Primera.valorUno+u) (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasC2Mixtas.segundoConTransferencia (condicionIff.mpr hi) (alTablero ha)

end
end ReinasC2Fisica
