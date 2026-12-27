import ReinasTrayecto

namespace ReinasDiscrepancia
open Finset ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical

/-- Cota inferior entrada a entrada del producto de la matriz por su traspuesta. -/
def solape {m : ℕ} (p : Fin m → Fin m → ℝ) (κ : ℝ) : Prop :=
  ∀ i k, κ / (m : ℝ) ≤ ∑ j, p i j * p k j

/-- Columnas originales disponibles simultáneamente para ambas filas. -/
def comunes {n : ℕ} (L : Finset ℕ) (i k : Fin n) :=
  univ.filter (fun j : Fin n => cuatro i j ⊆ L ∧ cuatro k j ⊆ L)

/-- La condición de la derecha admite γ = κ/2, y también γ = 1 - √(1 - κ)
cuando κ ≤ 1. -/
def LeySegundaSolape : Prop :=
  ∀ {m : ℕ} {p : Fin m → Fin m → ℝ} {κ γ : ℝ},
    bistocastica p → solape p κ → 1 - κ ≤ (1 - γ)^2 → segunda p γ

/-- Si C < 2, la cota superior de difusión por sí sola da una brecha 2 - C. -/
def LeySolapeDifusion : Prop :=
  ∀ {m : ℕ} {p : Fin m → Fin m → ℝ} {C : ℝ},
    bistocastica p → (∀ i j, p i j ≤ C / (m : ℝ)) → solape p (C * (2 - C))

/-- Solo se usan los pesos positivos y las ecuaciones sobre las líneas vivas. -/
def LeyBistocasticaReal : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {R G : Fin (n-t) → Fin n},
    numerados π t z R G →
    (∀ S ∈ atomos n (vivas π t z), 0 < q S) →
    (∀ j ∈ vivas π t z, ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1) →
    bistocastica (axialReal (vivas π t z) q R G)

/-- Conteo en la máscara física, antes de cualquier numeración local. -/
def LeySolapeComunes : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {R G : Fin (n-t) → Fin n}
    {a η : ℝ}, numerados π t z R G → 0 ≤ a →
    (∀ i j : Fin n, cuatro i j ⊆ vivas π t z → a / ((n-t : ℕ) : ℝ) ≤ q (cuatro i j)) →
    (∀ i k : Fin n, i.val ∈ vivas π t z → k.val ∈ vivas π t z →
      η * ((n-t : ℕ) : ℝ) ≤ ((comunes (vivas π t z) i k).card : ℝ)) →
    solape (axialReal (vivas π t z) q R G) (η * a^2)

def LeyPerfilSolape : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ κ : ℝ},
    (∀ S ∈ atomos n (vivas π t z), 0 < q S) →
    (∀ j ∈ vivas π t z, ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1) →
    (∀ i j : Fin n, cuatro i j ⊆ vivas π t z → q (cuatro i j) ≤ C/((n-t:ℕ):ℝ)) →
    (∀ j ∈ vivas π t z, 2*n ≤ j → c ≤ q {j}) →
    (∃ w : ℕ → ℝ, ∀ S ∈ atomos n (vivas π t z),
      (if S.card = 4 then q S * (1 - q S)^3 else q S) = Real.exp (∑ j ∈ S, w j)) →
    (∀ R G, numerados π t z R G → solape (axialReal (vivas π t z) q R G) κ) →
    1 - κ ≤ (1 - γ)^2 → Perfil π t z q C c γ

end
end ReinasDiscrepancia
