import ReinasEnergia.VariacionMeta
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
open scoped Topology
set_option maxHeartbeats 900000

def LeyCierreVariacion : Prop :=
  ∀ (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz),
    (∃ U c, AproximantesNodos U c) → PaquetesDeFila D →
    (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (D k n).p = inicial P det B T k n ∧
      ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    DatosArranque det M₂ B T J L → SumaAcotada J → SumaAcotada L → SumaAcotada b →
    (∀ (F : Perfil) (hp : Fisico F), ∀ δ, 0 < δ → δ ≤ 1 →
     DatosL2 F (columnas F) (operador hp) Representa δ →
     ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Rama F p (junta (estacionarios J L b) B j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q (logPredictor P det J L b)) c


end
end ReinasEnergia
