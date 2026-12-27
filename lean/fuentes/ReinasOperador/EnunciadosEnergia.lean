import ReinasOperador.EnunciadosHilbert
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Energía de las cuatro familias con proyección axial

El peso de celda se expresa respecto de la medida de área. En el tablero
finito esa medida vale 1/n² por casilla y la de línea vale 1/n por línea.
La cota inferior uniforme de la holgura puede diferir de la del peso.
-/

namespace ReinasOperador
open MeasureTheory
noncomputable section

def brechaEnergia (α β : ℝ) := min 1 (min (α/3) (β/4))

def LeyBrechaPos : Prop := ∀ {α β : ℝ}, 0 < α → 0 < β → 0 < brechaEnergia α β

section
variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- μ mide celdas y ν mide las dos familias oblicuas juntas. r, c, d, a
son las cuatro componentes levantadas a celdas, v las oblicuas en ν.
La identidad axial incluye el producto de las dos medias. -/
structure CorteEnergia (μ : Measure Ω) (ν : Measure Λ)
    (p : Ω → ℝ) (h : Λ → ℝ) (S Q : ℝ) where
  r : Ω → ℝ
  c : Ω → ℝ
  d : Ω → ℝ
  a : Ω → ℝ
  v : Λ → ℝ
  mr : ℝ
  mc : ℝ
  intRC : Integrable (fun y => (r y + c y)^2) μ
  intDA : Integrable (fun y => d y ^ 2 + a y ^ 2) μ
  intV : Integrable (fun z => v z ^ 2) ν
  intP : Integrable (fun y => p y * (r y + c y + d y + a y)^2) μ
  intH : Integrable (fun z => h z * v z ^ 2) ν
  axial : (∫ y, (r y + c y)^2 ∂μ) = S - (∫ z, v z ^ 2 ∂ν) + 2 * mr * mc
  oblicua : (∫ y, d y ^ 2 + a y ^ 2 ∂μ) ≤ ∫ z, v z ^ 2 ∂ν
  energia : Q = (∫ y, p y * (r y + c y + d y + a y)^2 ∂μ) +
    (∫ z, h z * v z ^ 2 ∂ν) + (mr - mc)^2 / 2

def LeyCoercivaEnergia : Prop :=
  ∀ {E Ω Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Λ] (K : E →L[ℝ] E)
    (μ : Measure Ω) (ν : Measure Λ) {p : Ω → ℝ} {h : Λ → ℝ} {α β : ℝ},
    0 < α → 0 < β → (∀ᵐ y ∂μ, α ≤ p y) → (∀ᵐ z ∂ν, β ≤ h z) →
    (∀ u : E, Nonempty (CorteEnergia μ ν p h (‖u‖^2) (innerₗ E (u + K u) u))) →
    ∀ u : E, brechaEnergia α β * ‖u‖^2 ≤ innerₗ E (u + K u) u

end

section
variable {ι : Type} [Fintype ι] {n : ℕ}

def mediaLinea (s : ℝ) (f : ι → ℝ) := s * ∑ i, f i

def mediaCelda (s : ℝ) (f : Fin n → Fin n → ℝ) :=
  mediaLinea s fun i => mediaLinea s (f i)

/-- D y A identifican las diagonales de cada celda. Las dos familias
usan copias distintas del mismo tipo de etiquetas, incluso si se añaden
líneas vacías. No se presupone la contracción de sus elevaciones. -/
structure CorteTablero (s : ℝ) (D A : Fin n → Fin n → ι)
    (p : Fin n → Fin n → ℝ) (hD hA : ι → ℝ) (S Q : ℝ) where
  r : Fin n → ℝ
  c : Fin n → ℝ
  d : ι → ℝ
  a : ι → ℝ
  norma : S = mediaLinea s (fun i => r i ^ 2) + mediaLinea s (fun j => c j ^ 2) +
    (mediaLinea s (fun k => d k ^ 2) + mediaLinea s (fun k => a k ^ 2))
  energia : Q = mediaCelda s (fun i j =>
        p i j * (r i + c j + d (D i j) + a (A i j))^2) +
    (mediaLinea s (fun k => hD k * d k ^ 2) + mediaLinea s (fun k => hA k * a k ^ 2)) +
    (mediaLinea s r - mediaLinea s c)^2 / 2

def LeyCoercivaTablero : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {n : ℕ} (K : E →L[ℝ] E) (s : ℝ) (D A : Fin n → Fin n → ι)
    {p : Fin n → Fin n → ℝ} {hD hA : ι → ℝ} {α β : ℝ},
    0 ≤ s → s * n = 1 → (∀ i, Function.Injective (D i)) → (∀ i, Function.Injective (A i)) →
    0 < α → 0 < β → (∀ i j, α ≤ p i j) → (∀ k, β ≤ hD k) → (∀ k, β ≤ hA k) →
    (∀ u : E, Nonempty (CorteTablero s D A p hD hA (‖u‖^2) (innerₗ E (u + K u) u))) →
    ∀ u : E, brechaEnergia α β * ‖u‖^2 ≤ innerₗ E (u + K u) u

end
end
end ReinasOperador
