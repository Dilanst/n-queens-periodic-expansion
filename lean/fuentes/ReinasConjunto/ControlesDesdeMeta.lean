import ReinasConjunto.ControlesMeta
import ReinasCoste.FilasDesdeMeta

/-!
# Enunciados corregidos de K4 y K5: tablas físicas desde un tamaño N

La primera versión de K4 y K5 tenía la hipótesis `∀ n, 0 < n → TablaFis c K n (P n)`, que ninguna familia cumple, y era
vacía. Aquí se enuncian con `ReinasCoste.TablasDesde c K P` (desde un tamaño N), que sí se cumple
(`ReinasCoste.ControlTablasDesde`).
-/

namespace ReinasConjunto
open Filter Topology
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas ReinasPaso
noncomputable section

/-- K4 corregido. -/
def LeyTauLazosDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    ReinasCoste.TablasDesde c K P → ReinasCoste.MuestreaPerfil p P →
    ∃ τ : ℕ → ℝ, ∀ j : ℕ, 1 ≤ j → Plano (fun n : ℕ => (n:ℝ)^j * bLazos P j n) (τ (j+1))

/-- K5 corregido. -/
def LeyC2ConjuntaDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    ReinasCoste.TablasDesde c K P → ReinasCoste.MuestreaPerfil p P →
    ∃ τ₂ τ₃ : ℝ, ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ} {Pr det M₂ : ℕ → ℝ}
      {T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {d₀ d₁ : ℝ},
      Suficiente 2 J lam cara fuera σ → PorFilas d J lam cara fuera σ →
      InicioNeto (fun n => (d n).p) Pr det (bLazos P) T J → DatosArranque det M₂ (bLazos P) T E L →
      RestosDos E L b → Plano (estacionarios E L b 1) d₀ →
      Tendsto (estacionarios E L b 2) atTop (𝓝 d₁) →
      ConcluyeDos (logPredictor Pr det E L b) (d₀ + τ₂) (d₁ + τ₃)

end
end ReinasConjunto
