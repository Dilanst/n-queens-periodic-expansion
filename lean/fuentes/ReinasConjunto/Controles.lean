import ReinasConjunto.ControlesMeta
import ReinasCoste.Final
import ReinasCoste.Puente
import ReinasCoste.FilasCierre
import ReinasEstabilidad.Periodos
import ReinasPaso.Enlace

/-!
# Pruebas de los controles conjuntos

K1, K2 y K3 no tienen hipótesis abiertas. K4 y K5 dependen de las dos leyes de la fila 1 de lazos,
`LeyMallaCasillas` y `LeyMayoranteDiadica`, como `filasC2Cond`.
-/

namespace ReinasConjunto
open Filter Topology
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas ReinasPaso
noncomputable section

/-- K1: es `b0PredictorFinal` de lazos, sin cambios. -/
theorem costeUniversalLazos : LeyCosteUniversalLazos :=
  fun U s p h => ReinasCoste.b0PredictorFinal U s p h

/-- K2: las dos expresiones coinciden por definición. -/
theorem leyEstacionarios : LeyEstacionarios := fun _ _ _ _ _ => rfl

/-- K3: la conclusión `ErrorO 3` de la ley de coeficientes es la entrada del puente de cor:second. -/
theorem coeficientesC2 : LeyCoeficientesC2 := by
  intro F D P det M₂ B T J L b hF hD hk hA hJ hL hb hR d τ hd hτ cerr hlim
  have h := coeficientesPredictor F D P det M₂ B T J L b hF hD hk hA hJ hL hb hR
  dsimp only at h
  have he := ((h.2.2) d τ hd hτ).2
  have hp := ReinasCoste.puenteCorolario _ _ _ cerr he hlim
  exact ⟨hp.1, hp.2.1⟩

/-- L4 de lazos con las dos leyes de la fila 1, como en `filasC2Cond`. -/
theorem l4Cond (hm : ReinasCoste.LeyMallaCasillas) (hd : ReinasCoste.LeyMayoranteDiadica) :
    ReinasCoste.LeyL4 :=
  ReinasCoste.reduccionL4 (ReinasCoste.reduccionL4Diagrama ReinasCoste.campoEnCasillas hm ReinasCoste.capas
    (ReinasCoste.reduccionMayorante ReinasCoste.campoEnCasillas hm hd))

/-- K4, condicional a la fila 1 de lazos. -/
theorem tauLazosCond (hm : ReinasCoste.LeyMallaCasillas) (hd : ReinasCoste.LeyMayoranteDiadica) :
    LeyTauLazos := by
  intro c K p P hT hM
  have h : ∀ j : ℕ, ∃ t : ℝ, 1 ≤ j → Plano (fun n : ℕ => (n:ℝ)^j * bLazos P j n) t := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨N, coef, L, τ, -, -, -, -, h5⟩ := l4Cond hm hd c K p P hT hM j hj
      exact ⟨∑ t, τ t, fun _ => h5⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose τ hτ using h
  exact ⟨fun k => τ (k - 1), fun j hj => by simpa using hτ j hj⟩

/-- K5, condicional a la fila 1 de lazos: τ₂ y τ₃ salen de `filasC2Cond` y sólo dependen de las tablas. -/
theorem c2ConjuntaCond (hm : ReinasCoste.LeyMallaCasillas) (hd : ReinasCoste.LeyMayoranteDiadica) :
    LeyC2Conjunta := by
  intro c K p P hT hM
  obtain ⟨⟨τ₂, h2⟩, τ₃, h3⟩ := ReinasCoste.filasC2Cond hm hd c K p P hT hM
  refine ⟨τ₂, τ₃, ?_⟩
  intro d J lam cara fuera σ Pr det M₂ T E L b d₀ d₁ hS hF hI hA hR hd₀ hd₁
  exact porPartes hS hF hI hA hR hd₀ h2 hd₁ h3

end
end ReinasConjunto
