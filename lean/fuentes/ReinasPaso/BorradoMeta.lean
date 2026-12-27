import ReinasPaso.Base

namespace ReinasPaso
open Finset
noncomputable section
open scoped Classical

/-- Masa retirada al borrar las cuatro líneas de e y peso total de las
incidencias de las casillas retiradas con las líneas restantes. -/
def LeyQuita : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {e : Fin s},
    (∀ i, 0 ≤ p i) → (∀ i, (a i).card ≤ 4) → (a e).card = 4 →
    (∀ i, i ≠ e → ((a i) ∩ (a e)).card ≤ 1) →
    (∀ j ∈ a e, (∑ i ∈ univ.filter (fun i => j ∈ a i), p i) = 1) →
    let U := univ.filter fun i => ¬ Disjoint (a i) (a e)
    (∑ i ∈ U, p i) = 4 - 3*p e ∧
      (∑ i ∈ U, p i * ((a i \ a e).card:ℝ)) ≤ 12

end
end ReinasPaso
