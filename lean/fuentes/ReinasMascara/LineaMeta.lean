import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def LeyEscala : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ},
    0 ≤ δ → Banda a I J x g δ γ → (∀ j, |v j| ≤ 1/4) →
    (∀ j ∈ J, margen a I (cambia a x v) j = 1) →
    ∀ j ∈ J, |v j| ≤ (Real.exp 1)^2 * δ * (1 + ∑ k, |v k|)

def LeyLectura : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {i : Fin s} {v : Fin r → ℝ} {t : ℝ},
    0 ≤ t → (a i).card ≤ 4 → (∀ j ∈ a i, |v j| ≤ t) → |lectura a v i| ≤ 4 * t

end
end ReinasMascara
