import ReinasTrayecto.Base

namespace ReinasTrayecto
open ReinasMascara Finset

/-- El término de proyección completa la cota de energía en la dirección nula. -/
def LeyProyectada : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g : Fin r → ℝ} {δ γ : ℝ},
    0 < γ → Banda a univ univ p g δ γ → (∑ i, g i ^ 2) ≠ 0 →
      ∀ v : Fin r → ℝ, min γ 1 * (∑ i, v i ^ 2) ≤
        energia a univ p v + (∑ i, g i * v i)^2 / (∑ i, g i ^ 2)

end ReinasTrayecto
