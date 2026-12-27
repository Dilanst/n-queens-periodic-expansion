import ReinasTrayecto

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasOperador ReinasEnergia ReinasGanancia

/-- Una vez transferido el desarrollo, la combinación de las dos filas
caracteriza el límite incluso cuando hay cancelación entre ellas. -/
def LeyCriterioUnido : Prop :=
  ∀ {ℓ : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x y : ℝ}, TransferidaDos ℓ u →
    (ConcluyeDos ℓ x y ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (u 1 n - x) + u 2 n) Filter.atTop (nhds y))

/-- Aplicación a la trayectoria con un único límite para las dos filas. -/
def LeyUnido : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → Realizacion X J a ρ lam cara fuera σ →
    InicioNeto (fun n => (X n).origen) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
      junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂) →
    ConcluyeDos (logPredictor P det E L b) 𝔠 c₂

end ReinasDiscrepancia
