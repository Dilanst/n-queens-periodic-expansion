import ReinasConjunto.ControlesDesdeMeta
import ReinasConjunto.Controles
import ReinasCoste.FilasDesde
import ReinasPaso.Enlace

/-!
# K4 y K5 corregidos

Con las leyes de lazos con las tablas físicas desde un tamaño N y `porPartes` de la parte del predictor.
Sus hipótesis se cumplen: `ReinasCoste.controlTablasDesde` da una familia de tablas que las satisface.
-/

namespace ReinasConjunto
open Filter Topology
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas ReinasPaso
noncomputable section

/-- K4 corregido, desde `l4Desde`. -/
theorem tauLazosDesde : LeyTauLazosDesde := by
  intro c K p P hT hM
  have h : ∀ j : ℕ, ∃ t : ℝ, 1 ≤ j → Plano (fun n : ℕ => (n:ℝ)^j * bLazos P j n) t := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨N, coef, L, τ, -, -, -, -, h5⟩ := ReinasCoste.l4Desde c K p P hT hM j hj
      exact ⟨∑ t, τ t, fun _ => h5⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose τ hτ using h
  exact ⟨fun k => τ (k - 1), fun j hj => by simpa using hτ j hj⟩

/-- K5 corregido, desde `filasC2Desde` y `porPartes`. -/
theorem c2ConjuntaDesde : LeyC2ConjuntaDesde := by
  intro c K p P hT hM
  obtain ⟨⟨τ₂, h2⟩, τ₃, h3⟩ := ReinasCoste.filasC2Desde c K p P hT hM
  refine ⟨τ₂, τ₃, ?_⟩
  intro d J lam cara fuera σ Pr det M₂ T E L b d₀ d₁ hS hF hI hA hR hd₀ hd₁
  exact porPartes hS hF hI hA hR hd₀ h2 hd₁ h3

end
end ReinasConjunto
