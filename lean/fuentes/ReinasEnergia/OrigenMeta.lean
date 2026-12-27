import ReinasEnergia.Criterio
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
open scoped Topology
set_option maxHeartbeats 900000

/-- Los valores de un campo en h=1/n y sus coeficientes, antes de quitar polos. -/
structure CampoRaiz where
  valor : ℕ → ℝ
  coef : ℕ → ℕ → ℝ

def SumaAcotada (u : CampoRaiz) : Prop :=
  ∃ (M R : ℝ) (N : ℕ), 0 ≤ M ∧ 0 ≤ R ∧ ∀ n ≥ N, 0 < n →
    Tendsto (fun k => sumaMalla u.coef k n) atTop (𝓝 (u.valor n)) ∧
    ∀ j, |u.coef j n| ≤ M*R^j

def RestoCampo (u : CampoRaiz) (k n : ℕ) := u.valor n - sumaMalla u.coef k n

def LeyRestoCampo : Prop :=
  ∀ {u}, SumaAcotada u → ∀ k : ℕ, ErrorO (k+1) (RestoCampo u k)

def estacionarios (J L b : CampoRaiz) (j n : ℕ) :=
  -J.coef (j+1) n - L.coef (j+2) n + b.coef j n

def logBase (P det : ℕ → ℝ) (n : ℕ) :=
  P n - (1/2)*Real.log (det n) + (1/2)*Real.log (4*Real.pi*n)

def logPredictor (P det : ℕ → ℝ) (J L b : CampoRaiz) (n : ℕ) :=
  logBase P det n + (n:ℝ)*(J.valor n - J.coef 0 n) + (n:ℝ)^2*L.valor n -
  b.valor n + b.coef 0 n

def IdentidadesOrigen (det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L : CampoRaiz) : Prop :=
  ∀ᶠ n in atTop, 0 < det n ∧ B 0 n = -(3/2)*M₂ n ∧ T 0 n = 0 ∧
    J.coef 1 n = (3/2)*M₂ n - 6*M₂ n ∧ L.coef 0 n = 0 ∧ L.coef 1 n = 0 ∧
    L.coef 2 n = 3*M₂ n

def LeyOrigen : Prop :=
  ∀ {P det M₂ B T J L b}, IdentidadesOrigen det M₂ B T J L →
    SumaAcotada J → SumaAcotada L → SumaAcotada b → ∀ k : ℕ, ErrorO (k+1)
    (fun n => principal P det principalExacto B T n - logPredictor P det J L b n -
      parcial (estacionarios J L b) k n)

def LeyCierreCampos : Prop :=
  ∀ (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz),
    (∃ U c, AproximantesNodos U c) → PaquetesDeFila D →
    (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (D k n).p = inicial P det B T k n ∧
      ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    IdentidadesOrigen det M₂ B T J L → SumaAcotada J → SumaAcotada L → SumaAcotada b →
    (∀ (F : Perfil) (hp : Fisico F), ∀ δ, 0 < δ → δ ≤ 1 →
     DatosL2 F (columnas F) (operador hp) Representa δ →
     ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Rama F p (junta (estacionarios J L b) B j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q (logPredictor P det J L b)) c

end
end ReinasEnergia
