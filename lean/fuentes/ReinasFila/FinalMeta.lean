import ReinasFila.InjertoMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

/-- Criterio de segundo orden después de descargar la parte marginal.
La tabla y su límite conjunto se conservan, sin cambiar la normalización. -/
def LeyCierreResto : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ}
    {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → MallasResto X a ρ →
    InicioNeto (fun n => (X n).origen) P det (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J →
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ =>
        (n:ℝ) * (junta (estacionarios E L b) (fun j i => F j (T i)) 1 n - 𝔠) +
        junta (estacionarios E L b) (fun j i => F j (T i)) 2 n) Filter.atTop (nhds c₂))

end
end ReinasFila
