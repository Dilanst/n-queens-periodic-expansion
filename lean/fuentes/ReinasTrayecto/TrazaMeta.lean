import ReinasTrayecto.Base

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara
noncomputable section
open scoped Classical

/-- Traza y suma de cuadrados de la matriz de cruces con el proyector de calibre,
una vez restada la identidad. -/
def LeyTrazaFisica : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g : Fin r → ℝ} {D γ : ℝ},
    0 < n → r ≤ 6*n → 0 ≤ D → Banda a univ univ p g (D/(n:ℝ)) γ →
    equilibrioEn a univ p univ → (∑ i, g i ^ 2) ≠ 0 →
    let Z := ∑ i, g i ^ 2
    let W := fun i j => cruce a univ p i j + g i * g j / Z
    (∑ i, (W i i - 1)) = 1 ∧
      (∑ i, ∑ j, (W i j - (if i = j then 1 else 0))^2) ≤ 2*((6*D)^2 + 1)

end
end ReinasTrayecto
