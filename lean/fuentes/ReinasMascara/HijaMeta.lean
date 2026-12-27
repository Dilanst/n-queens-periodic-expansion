import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Los pesos de la hija se toman directamente de la madre.
No se exige equilibrio ni control sobre una hija ya equilibrada. -/
def LeyHija : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g : Fin r → ℝ}
    {δ γ : ℝ} {e : Fin s}, 0 ≤ δ → Banda a univ univ p g δ γ →
    equilibrioEn a univ p univ → (a e).card = 4 →
    Banda a (retirados a e)ᶜ (a e)ᶜ p g (4*δ) (γ-16*δ)

end
end ReinasMascara
