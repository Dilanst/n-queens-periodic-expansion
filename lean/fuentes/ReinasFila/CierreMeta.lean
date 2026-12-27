import ReinasFila.LocalMeta
import ReinasFila.OrigenMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

/-- Criterios locales antes de tomar la media del árbol. La previsibilidad
se pide sólo en las dimensiones a partir de N. -/
def MallasFila (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A B K : ℝ) (P N : ℕ), 0 ≤ A ∧ 0 < B ∧ 0 ≤ K ∧
    ∀ n ≥ N, 0 < n → ∃ (D : DatosTC n) (L : Fin D.p → ℝ) (p : ℕ)
      (F : Fin p → Vista n → ℝ),
      (X n).desvio = totalTC D ∧ D.p ≤ P ∧ MallaInicial D 1 id L ∧
      (p : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) ∧ Previsible (X n) ∧
      PorCasillas D (X n) b ρ F A B

def LeyMallas : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ},
    BaseTC X J a ρ lam cara fuera σ → MallasFila X a ρ → MallasActivas X a ρ

def LeyCierreFila : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → MallasFila X a ρ →
    InicioNeto (fun n => (X n).origen) P det B T J → InicioTC det M₂ B T E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
        junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂))

def LeyCierreConCoste : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ}
    {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → MallasFila X a ρ →
    InicioNeto (fun n => (X n).origen) P det (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J →
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ =>
        (n:ℝ) * (junta (estacionarios E L b) (fun j i => F j (T i)) 1 n - 𝔠) +
        junta (estacionarios E L b) (fun j i => F j (T i)) 2 n) Filter.atTop (nhds c₂))

end
end ReinasFila
