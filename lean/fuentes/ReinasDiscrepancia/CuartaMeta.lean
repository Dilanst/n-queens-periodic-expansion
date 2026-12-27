import ReinasTrayecto

namespace ReinasDiscrepancia
open ReinasMascara Finset
noncomputable section

/-- Suma de los productos de las cuatro esquinas, con índices repetidos incluidos. -/
def cuatroTraza {m : ℕ} (E : Fin m → Fin m → ℝ) :=
  ∑ i, ∑ k, ∑ j, ∑ l, E i j * E k j * E k l * E i l

/-- La traza de cuarto orden controla la norma sobre todos los vectores. -/
def LeyNormaCuarta : Prop :=
  ∀ {m : ℕ} {E : Fin m → Fin m → ℝ} {r : ℝ}, cuatroTraza E ≤ r^4 →
    ∀ z : Fin m → ℝ, (∑ i, (∑ j, E i j * z j)^2) ≤ r^2 * ∑ j, (z j)^2

/-- Para vectores centrados, la perturbación reduce la brecha a lo sumo en r. -/
def LeySegundaSuma : Prop :=
  ∀ {m : ℕ} {V E : Fin m → Fin m → ℝ} {γ r : ℝ},
    segunda V γ → 0 ≤ r → γ ≤ 1 → cuatroTraza E ≤ r^4 →
    segunda (fun i j => V i j + E i j) (γ-r)

end
end ReinasDiscrepancia
