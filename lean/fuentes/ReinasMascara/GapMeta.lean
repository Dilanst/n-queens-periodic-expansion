import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

def parte (O : Finset (Fin r)) (v : Fin r → ℝ) (j : Fin r) :=
  if j ∈ O then v j else 0

def pleno (c γ : ℝ) := γ*c/(2*c+8+γ)

/-- En cada línea oblicua basta un átomo unario de masa al menos c. -/
def LeyGapVacantes : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {O : Finset (Fin r)}
    {c : ℝ}, (∀ i, 0 ≤ q i) → (∀ j ∈ O, ∃ i, a i = {j} ∧ c ≤ q i) →
    ∀ v, c * (∑ j, (parte O v j)^2) ≤ energia a univ q v

/-- Transferencia de la coercividad axial con un solo calibre. -/
def LeyGapCompleto : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {g : Fin r → ℝ}
    {O : Finset (Fin r)} {c γ : ℝ}, 0 < c → 0 < γ → (∀ i, 0 ≤ q i) →
    (∀ i, (a i).card ≤ 4) → equilibrioEn a univ q univ →
    (∀ v, c * (∑ j, (parte O v j)^2) ≤ energia a univ q v) →
    (∀ v, calibre univ g v → γ * (∑ j, (parte Oᶜ v j)^2) ≤ energia a univ q (parte Oᶜ v)) →
    brecha a univ univ q g (pleno c γ)

end
end ReinasMascara
