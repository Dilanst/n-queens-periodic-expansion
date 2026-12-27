import ReinasGanancia.EnunciadosInversa
import ReinasTaylor.Base
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Inversión y regularidad de la corrección

El espacio real E contiene las clases. El índice ι conserva los puntos
físicos y sus valores prescritos, incluidos los de las caras. La norma
hilbertiana controla las secciones y la variación en L¹ se utiliza
mediante la dualidad con los representantes acotados.
-/
namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set
noncomputable section

def LeyInversaHilbert : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) {δ : ℝ}, 0 < δ →
    (∀ u : E, δ * ‖u‖^2 ≤ innerₗ E (u + K u) u) →
    ∃ L : E →L[ℝ] E, (∀ v, L v + K (L v) = v) ∧ (∀ u, L (u + K u) = u) ∧
      ‖L‖ ≤ δ⁻¹ ∧ ∀ v, ‖L v‖ ≤ δ⁻¹ * ‖v‖

def LeyNucleoHilbert : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : ι → ι → ℝ) (c : ι → E) (K : E →L[ℝ] E) {δ : ℝ},
    (∀ x y, H x y = H y x) →
    (∀ u v, innerₗ E (K u) v = innerₗ E u (K v)) →
    0 < δ → (∀ u : E, δ * ‖u‖^2 ≤ innerₗ E (u + K u) u) →
    ∃ N : Nucleo ι E, N.H = H ∧ N.c = c ∧ N.q = innerₗ E ∧ N.K = K.toLinearMap ∧
      ∀ v, ‖N.L v‖ ≤ δ⁻¹ * ‖v‖

def costeHilbert (δ A B : ℝ) := A + B * (δ⁻¹ * B)

section
variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

def correccion (N : Nucleo ι E) (x y : ι) : ℝ := N.J x y + N.H x y

/-- η es una cota de la variación de columnas contra la bola unidad de L∞.
En particular basta la cota L¹ de la diferencia y la desigualdad de Hölder. -/
def VariacionL1 (N : Nucleo ι E) (R : (ι → ℝ) → E → Prop) (x x' : ι) (η : ℝ) : Prop :=
  ∀ (f : ι → ℝ) (v : E) (C : ℝ), R f v → 0 ≤ C → (∀ y, |f y| ≤ C) →
    |N.q (N.c x' - N.c x) v| ≤ η * C

structure EstimaHilbert (N : Nucleo ι E) (R : (ι → ℝ) → E → Prop) (δ A B : ℝ) : Prop where
  cota : ∀ x y, |correccion N x y| ≤ B * (δ⁻¹ * B)
  jota : ∀ x y, |N.J x y| ≤ costeHilbert δ A B
  cambio : ∀ x x' y η, VariacionL1 N R x x' η →
    |correccion N x' y - correccion N x y| ≤ η * costeHilbert δ A B ∧
    |correccion N y x' - correccion N y x| ≤ η * costeHilbert δ A B

end

def LeyCorreccionHilbert : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Nucleo ι E) {R : (ι → ℝ) → E → Prop} {δ A B : ℝ},
    Secciones N R → N.q = innerₗ E → 0 < δ → 0 ≤ A → 0 ≤ B →
    (∀ v, ‖N.L v‖ ≤ δ⁻¹ * ‖v‖) → (∀ x y, |N.H x y| ≤ A) →
    (∀ x, ‖N.c x‖ ≤ B) → EstimaHilbert N R δ A B

/-- e parametriza una hoja. Solo se piden diferencias en el intervalo de esa hoja. -/
def LeyLipHilbert : Prop :=
  ∀ {ι E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo ι E)
    {R : (ι → ℝ) → E → Prop} {δ A B D a b : ℝ} (e : ℝ → ι),
    EstimaHilbert N R δ A B →
    (∀ z ∈ Icc a b, ∀ z' ∈ Icc a b, VariacionL1 N R (e z) (e z') (D * |z'-z|)) →
    ∀ y, Lip a b (D * costeHilbert δ A B) (fun z => correccion N (e z) y) ∧
         Lip a b (D * costeHilbert δ A B) (fun z => correccion N y (e z))

end
end ReinasOperador
