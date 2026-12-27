import ReinasPaso.Base
namespace ReinasPaso
open Finset
noncomputable section
open scoped Classical

/-- Parte disponible de una oblicua libre, repartida por intervalos.
S representa E(Bτ) ∩ f, de modo que no se vuelven a descontar las celdas
de la diagonal opuesta. La observación se normaliza por n, no por m. -/
def observaOblicua {ι κ : Type} [DecidableEq κ] (S : Finset ι) (I : ι → κ)
    (n : ℕ) (j : κ) : ℝ := ((S.filter fun e => I e = j).card : ℝ) / n

/-- Cada objetivo está acotado por la densidad máxima x² multiplicada
por la longitud del tramo. La longitud total es a lo sumo una unidad. -/
def LeyObjetivosOblicua : Prop :=
  ∀ {κ : Type} (t : Finset κ) (F l : κ → ℝ) (x : ℝ),
    (∀ j ∈ t, F j ≤ x^2 * l j) → (∑ j ∈ t, l j) ≤ 1 →
    (∑ j ∈ t, F j) ≤ x^2

/-- El mapa I asigna una única etiqueta de la partición a cada celda.
F son los objetivos. Se usa sólo la discrepancia de esta oblicua. -/
def LeyLongitudLlegada : Prop :=
  ∀ {ι κ : Type} [DecidableEq κ] (S : Finset ι) (t : Finset κ) (I : ι → κ)
    (F : κ → ℝ) {m n : ℕ} {b ρ : ℝ},
    0 < n → 0 < b → 0 ≤ ρ → b*n ≤ (m:ℝ) → (m:ℝ) ≤ b*n + 1 →
    (∀ e ∈ S, I e ∈ t) →
    (∑ j ∈ t, |observaOblicua S I n j - F j|) ≤ ρ →
    (∑ j ∈ t, F j) ≤ ((m:ℝ)/n)^2 →
    (S.card:ℝ)/m ≤ b + 1/(n:ℝ) + ρ/b

/-- La tolerancia adicional puede depender del corte ya escogido. -/
def LeyEligeLongitud : Prop :=
  ∀ α : ℝ, 0 < α →
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b = min α 1 / 8 ∧
    ∀ ε : ℝ, 0 < ε → ∃ (ρ : ℝ) (N : ℕ),
      0 < ρ ∧ ρ < ε ∧ ρ < α*b/4 ∧ 0 < N ∧
      ∀ n ≥ N, b + 1/(n:ℝ) + ρ/b < α

/-- Carga al llegar cuando la difusión y la comparación punto a punto
se obtienen por separado. El dato D ≤ 2p sigue siendo una hipótesis. -/
def LeyCargaOblicua : Prop :=
  ∀ {ι : Type} (S : Finset ι) (p D : ι → ℝ) {m : ℕ} {α C : ℝ},
    0 ≤ C → (S.card:ℝ)/m ≤ α →
    (∀ e ∈ S, p e ≤ C / m) → (∀ e ∈ S, D e ≤ 2*p e) →
    (∑ e ∈ S, p e) ≤ C*α ∧ (∑ e ∈ S, D e) ≤ 2*(C*α)

end
end ReinasPaso
