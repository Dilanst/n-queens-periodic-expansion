import ReinasExistencia.Base
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.GeomSum

/-!
Aproximación matricial por una suma geométrica finita. Todas las estimaciones
son por entradas o por sumas absolutas de filas y columnas. El índice de la
matriz puede ser cualquier tipo finito, con independencia de la malla.
-/

namespace ReinasExistencia
noncomputable section

def defectoMatriz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - V * D

def aproximanteMatriz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) (p : ℕ) : Matrix ι ι ℝ :=
  D * ∑ k ∈ Finset.range (p+1), (defectoMatriz V D)^k

def LeyProductoFila : Prop :=
  ∀ {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {c d : ℝ},
    (∀ i, (∑ k, |A i k|) ≤ c) → (∀ k j, |B k j| ≤ d) →
    ∀ i j, |(A * B) i j| ≤ c * d

def LeyProductoColumna : Prop :=
  ∀ {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {c d : ℝ},
    (∀ i k, |A i k| ≤ c) → (∀ j, (∑ k, |B k j|) ≤ d) →
    ∀ i j, |(A * B) i j| ≤ c * d

def LeyPotenciaMatriz : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} {a b h : ℝ},
    (∀ i j, |T i j| ≤ a * h^2) → (∀ i, (∑ k, |T i k|) ≤ b * h) →
    ∀ (p : ℕ) i j, |(T^(p+1)) i j| ≤ a * b^p * h^(p+2)

def LeyIdentidadInversa : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X W : Matrix ι ι ℝ}
    (V D : Matrix ι ι ℝ) (p : ℕ), X * W = 1 →
    X - aproximanteMatriz V D p =
      X * ((defectoMatriz V D)^(p+1) + (V - W) * aproximanteMatriz V D p)

/-- V representa la aproximación a W. Las sumas absolutas de X y del
defecto se toman por filas, las del aproximante por columnas. -/
def DatosInversa {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X W V D : Matrix ι ι ℝ) (p : ℕ) (a b C e F h : ℝ) : Prop :=
  X * W = 1 ∧
  (∀ i j, |defectoMatriz V D i j| ≤ a * h^2) ∧
  (∀ i, (∑ k, |defectoMatriz V D i k|) ≤ b * h) ∧
  (∀ i, (∑ k, |X i k|) ≤ C) ∧
  (∀ i j, |(W - V) i j| ≤ e * h^(p+2)) ∧
  (∀ j, (∑ k, |aproximanteMatriz V D p k j|) ≤ F)

def LeyInversa : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X W V D : Matrix ι ι ℝ}
    {p : ℕ} {a b C e F h : ℝ}, DatosInversa X W V D p a b C e F h →
    ∀ i j, |(X - aproximanteMatriz V D p) i j| ≤ C * (a * b^p + e * F) * h^(p+2)

def LeyInversaEscalada : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {X W V D : Matrix ι ι ℝ}
    {p : ℕ} {a b C e F h : ℝ}, DatosInversa X W V D p a b C e F h → 0 < h →
    ∀ i j, |(X - aproximanteMatriz V D p) i j / h| ≤ C * (a * b^p + e * F) * h^(p+1)

end
end ReinasExistencia
