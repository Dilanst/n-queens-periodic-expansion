import ReinasMomentos.DiscoComplejoMeta
import ReinasMomentos.Disco
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- La rama real queda determinada por la bola del único parámetro.
Se conservan las cuatro familias y todas las masas permanecen positivas. -/
def LeyDiscoFisico : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {t : ℝ}, 0 < n → Exacta x → |t| ≤ radioT bajo alto →
    let y := levanta x
    ∃! v : Indice n → ℝ, (∀ i, |v i| ≤ radioC bajo alto) ∧
      perfilMovido y t (giroRaiz y v) (giroMasa y v) ∧
      ∀ i, |giroRaiz y v i| ≤ 1/2 ∧ |giroMasa y v i| ≤ 1/2 ∧
        0 < masaNueva y (giroMasa y v) i

end
end ReinasMomentos
