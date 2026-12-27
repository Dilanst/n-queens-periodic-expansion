import ReinasOperador.EnunciadosEnergia
import ReinasOperador.EnunciadosMalla

namespace ReinasOperador
open ReinasGanancia ReinasTaylor MeasureTheory
noncomputable section

/-- Parte de DatosL2 que identifica las secciones y su acción. -/
structure SeccionesL2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Perfil) (c : Linea → E) (K : E →L[ℝ] E) (R : (Linea → ℝ) → E → Prop) : Prop where
  adj : ∀ u v, innerₗ E (K u) v = innerₗ E u (K v)
  resta : ∀ f g u v, R f u → R g v → R (fun x => f x - g x) (u-v)
  fila : ∀ y, R (fun x => Hfis P x y) (c y)
  accion : ∀ v, R (fun x => innerₗ E (c x) v) (K v)
  integrable : ∀ x, Integrable (fun y => Hfis P y x) tab
  par : ∀ x f v, R f v → Integrable (fun y => Hfis P y x * f y) tab ∧
    innerₗ E (c x) v = ∫ y, Hfis P y x * f y ∂tab

def LeyDatosEnergia : Prop :=
  ∀ {E Ω Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Perfil} {c : Linea → E} {K : E →L[ℝ] E} {R : (Linea → ℝ) → E → Prop}
    (μ : Measure Ω) (ν : Measure Λ) {p : Ω → ℝ} {h : Λ → ℝ} {α β : ℝ},
    SeccionesL2 P c K R → 0 < α → 0 < β → (∀ᵐ y ∂μ, α ≤ p y) → (∀ᵐ z ∂ν, β ≤ h z) →
    (∀ u : E, Nonempty (CorteEnergia μ ν p h (‖u‖^2) (innerₗ E (u + K u) u))) →
    DatosL2 P c K R (brechaEnergia α β)

/-- Aproximación por un tablero con las dos etiquetas vacías D = 0 y A = 0
en la numeración desplazada. O es la norma al cuadrado de la componente
ortogonal al espacio de escalones, donde opera la identidad. Basta una
aproximación unilateral de la forma en cada vector por separado. -/
structure AproximaEnergia (α β S Q ε : ℝ) where
  n : ℕ
  hn : 0 < n
  D : Fin n → Fin n → Fin (2*n)
  A : Fin n → Fin n → Fin (2*n)
  etiquetaD : ∀ i j, (D i j).val = n + i.val - j.val
  etiquetaA : ∀ i j, (A i j).val = i.val + j.val + 1
  p : Fin n → Fin n → ℝ
  hD : Fin (2*n) → ℝ
  hA : Fin (2*n) → ℝ
  hp : ∀ i j, α ≤ p i j
  hd : ∀ k, β ≤ hD k
  ha : ∀ k, β ≤ hA k
  O : ℝ
  Qn : ℝ
  positivo : 0 ≤ O
  corte : CorteTablero (1/(n:ℝ)) D A p hD hA (S-O) Qn
  error : Qn + O ≤ Q + ε

def LeyDatosTableros : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Perfil} {c : Linea → E} {K : E →L[ℝ] E} {R : (Linea → ℝ) → E → Prop} {α β : ℝ},
    SeccionesL2 P c K R → 0 < α → 0 < β →
    (∀ u : E, ∀ ε : ℝ, 0 < ε →
      Nonempty (AproximaEnergia α β (‖u‖^2) (innerₗ E (u + K u) u) ε)) →
    DatosL2 P c K R (brechaEnergia α β)

end
end ReinasOperador
