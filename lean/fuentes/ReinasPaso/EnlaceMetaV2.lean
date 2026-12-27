import ReinasPaso.PuenteMeta
import ReinasPaso.RaizFinitaMeta
import ReinasPaso.CierreMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Las probabilidades se normalizan sólo en los padres activos y el error
de acción se controla sobre la misma arista. La cola se estima en la ley q. -/
def PorFilas (d : ∀ n, Datos n) (J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (C A c d₀ E L V G : ℝ) (N : ℕ), ErrorO 4 η ∧
    0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 ≤ G ∧
    ∀ n ≥ N, 0 < n →
      Local (d n) J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ))) ∧
      ∃ q U : OrdenFila n → ProbFila n, (∀ π, Bethe (d n) π (q π) (U π) V G) ∧
        masaMala (d n) q ≤ A * Real.exp (-c*(n:ℝ))

def LeyDesdeProb : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ},
    PorFilas d J lam cara fuera σ → Fisicas d J lam cara fuera σ

def LeyPasoFisico : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ} {ℓ : ℕ → ℝ} {u : ℕ → ℕ → ℝ},
    Suficiente 2 J lam cara fuera σ → Fisicas d J lam cara fuera σ →
    RaizDos (fun n => (d n).p) ℓ u → TransferidaDos ℓ u

def LeyTransferenciaDos : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz},
    Suficiente 2 J lam cara fuera σ → PorFilas d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    TransferidaDos (logPredictor P det E L b) (junta (estacionarios E L b) B)

def LeyC2 : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → PorFilas d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (junta (estacionarios E L b) B 1) 𝔠 →
    Filter.Tendsto (junta (estacionarios E L b) B 2) Filter.atTop (nhds c₂) →
    ConcluyeDos (logPredictor P det E L b) 𝔠 c₂

def LeyC2Partes : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {d₀ d₁ τ₂ τ₃ : ℝ},
    Suficiente 2 J lam cara fuera σ → PorFilas d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (estacionarios E L b 1) d₀ → Plano (fun n => (n:ℝ)^1 * B 1 n) τ₂ →
    Filter.Tendsto (estacionarios E L b 2) Filter.atTop (nhds d₁) →
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 * B 2 n) Filter.atTop (nhds τ₃) →
    ConcluyeDos (logPredictor P det E L b) (d₀ + τ₂) (d₁ + τ₃)

end
end ReinasPaso
