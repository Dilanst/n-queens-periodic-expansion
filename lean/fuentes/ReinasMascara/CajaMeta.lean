import ReinasMascara.LineaMeta
import ReinasMascara.MinimoMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def LeyInterior : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ},
    0 < δ → 0 < γ → 1024 * (r:ℝ) * δ^2 < γ^2 → Banda a I J x g δ γ →
    calibre J g v → (∀ j, |v j| ≤ 1/4) → valor a I J x v ≤ 0 →
    (∑ j, |v j|) ≤ 16 * r * δ / γ ∧ ∀ j, |v j| < 1/4

def constante (C γ : ℝ) := (Real.exp 1)^2 * C * (1 + 96*C/γ)

def LeyBalanza : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {g : Fin r → ℝ} {C γ : ℝ},
    0 < n → r ≤ 6*n → 0 < C → 0 < γ → 6144*C^2 < n*γ^2 →
    Banda a I J x g (C/(n:ℝ)) γ →
    ∃ v : Fin r → ℝ, calibre J g v ∧ equilibrioEn a I (cambia a x v) J ∧
      ∀ j, |v j| ≤ constante C γ / (n:ℝ)

end
end ReinasMascara
