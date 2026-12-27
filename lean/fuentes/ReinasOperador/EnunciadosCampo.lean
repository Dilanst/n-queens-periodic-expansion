import ReinasGanancia.EnunciadosInversaEstable

namespace ReinasOperador
open ReinasGanancia ReinasExistencia
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def encadena (h : ℝ) (A B : Matrix ι ι ℝ) := h • (A*B)
def compone (h : ℝ) (A B : Matrix ι ι ℝ) := A + B + encadena h A B
def serie (h : ℝ) (U : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | p+1 => U + encadena h U (serie h U p)
def regular (h : ℝ) (G J : Matrix ι ι ℝ) (p : ℕ) :=
  compone h J (serie h (-(compone h G J)) p)
def campo (h : ℝ) (E G J : Matrix ι ι ℝ) (p : ℕ) :=
  E - regular h G J p

def LeyCompone : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (A B : Matrix ι ι ℝ),
    pasoInv h A * pasoInv h B = pasoInv h (compone h A B)
def LeySerie : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (U : Matrix ι ι ℝ) (p : ℕ),
    ∑ k ∈ Finset.range (p+1), (h • U)^k = pasoInv h (serie h U p)
def LeyRegular : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ) (p : ℕ),
    pasoInv h E - aproximanteMatriz (pasoInv h G) (pasoInv h J) p = h • campo h E G J p
def LeyCampo : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H J W G : Matrix ι ι ℝ} {h M C R : ℝ},
    MallaInv H J h M C → 0 ≤ R → Filas (W - pasoInv h H) (R*h^2) →
    Filas (pasoInv h G - pasoInv h H) (R*h^2) → 6*costeT M C R*h ≤ 1/2 →
    ∀ (p : ℕ) (e : ℝ), Entradas (W-pasoInv h G) (e*h^(p+2)) →
    ∃ X : Matrix ι ι ℝ, X*W = 1 ∧ W*X = 1 ∧ Filas X (2*costeD M) ∧
      ∀ (E : Matrix ι ι ℝ) (i j : ι),
        |(pasoInv h E - X) i j / h - campo h E G J p i j| ≤
        2*costeD M * (costeT M C R * (6*costeT M C R)^p + e * (2*costeD M)) * h^(p+1)
end
end ReinasOperador
