import ReinasEnergia.Base
import ReinasEnergia.MargenesRestoMeta

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 650000

/-- El perfil de las cuatro familias produce un único control cuadrático.
La constante precede al tamaño, la familia y la etiqueta, incluidas las vacías. -/
def LeyMargenesSegundo : Prop :=
  ∀ {P : Perfil}, Fisico P → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → Margenes n P (B/(n:ℝ)^2)

/-- Una sola recta en el cuadrado. Los ceros de fuera del soporte
se conservan en la suma y los cortes interiores se pagan una sola vez. -/
def LeySegundoRecta : Prop :=
  ∀ {P : Perfil}, Fisico P → ∃ B : ℝ, 0 ≤ B ∧
    ∀ {n : ℕ}, 0 < n → ∀ {l r z : ℝ} {L : Seccion} {g : Fin n → ℝ},
    0 ≤ l → l ≤ r → r ≤ 1 → |L.sx| ≤ 1 → |L.sy| ≤ 1 →
    (∀ t ∈ Icc l r, L.sx*t+L.tx ∈ Icc (0:ℝ) 1) →
    (∀ t ∈ Icc l r, L.sy*t+L.ty ∈ Icc (0:ℝ) 1) →
    Area l r (densidad P L) z → CeldasMargen l r (densidad P L) g →
    |(1/(n:ℝ))*(∑ j, g j) - z| ≤ B/(n:ℝ)^2

end
end ReinasEnergia
