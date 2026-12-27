import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- El escalado inicial puede perder una fracción de hasta 3δ por átomo.
La parte cuadrática conserva al menos la mitad de su brecha. -/
def LeyPerturba : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q x : Fin s → ℝ}
    {g : Fin r → ℝ} {δ γ : ℝ},
    0 ≤ δ → δ ≤ 1/6 → Banda a univ univ q g δ γ → equilibrioEn a univ q univ →
    (∀ i, (1-3*δ)*q i ≤ x i ∧ x i ≤ q i) → Banda a univ univ x g (3*δ) (γ/2)

/-- La solución de Poisson equilibrada se compara directamente con Bethe. -/
def LeyRepone : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q p : Fin s → ℝ}
    {g : Fin r → ℝ} {δ γ : ℝ},
    0 ≤ δ → Banda a univ univ q g δ γ → equilibrioEn a univ p univ →
    (∀ i, q i / 2 ≤ p i ∧ p i ≤ 2*q i) → Banda a univ univ p g (2*δ) (γ/2)

/-- Sólo los átomos con dos o más líneas requieren la cota de difusión. -/
def LeyCruces : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {δ : ℝ},
    0 ≤ δ → (∀ i, 2 ≤ (a i).card → q i ≤ δ) →
    (∀ i k, i ≠ k → ((a i) ∩ (a k)).card ≤ 1) →
    ∀ j k : Fin r, j ≠ k → cruce a univ q j k ≤ δ

end
end ReinasMascara
