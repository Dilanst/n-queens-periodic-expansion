import ReinasMomentos.DiscoCamposMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Las dos divisiones de la ecuación del perfil quedan simultáneamente a
distancia positiva del origen para toda coordenada del disco. -/
def LeyMargenC : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {t : ℂ}, 0 < n → Exacta x → ‖t‖ ≤ radioT bajo alto →
    ∀ v, bolaC (radioC bajo alto) v →
      ∀ i, let p := masaC (levanta x) v i
           1/2 ≤ ‖1 - t*p‖ ∧ 1/2 ≤ ‖1 - 4*t*p‖

end
end ReinasMomentos
