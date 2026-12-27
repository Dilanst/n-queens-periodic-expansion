import ReinasGanancia.EnunciadosInversaMalla
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ReinasGanancia
open ReinasExistencia Finset
noncomputable section

def LeyContraccionFila : Prop :=
  ∀ {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} {r : ℝ}, Filas T r →
    ∀ x : ι → ℝ, (∑ j, |Matrix.vecMul x T j|) ≤ (∑ j, |x j|) * r

def LeyInversionFinita : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W D : Matrix ι ι ℝ} {d : ℝ},
    Filas D d → Filas (defectoMatriz W D) (1/2) →
    ∃ X : Matrix ι ι ℝ, X*W = 1 ∧ W*X = 1 ∧ Filas X (2*d)

def LeyColumnaSerie : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {V D : Matrix ι ι ℝ} {d : ℝ},
    0 ≤ d → Columnas D d → Columnas (defectoMatriz V D) (1/2) →
    ∀ p : ℕ, Columnas (aproximanteMatriz V D p) (2*d)

/-- Se aplica al operador W y su sustituto V de precisión p. La cota de
las filas de la inversa y la de las columnas de la serie son conclusiones. -/
def LeyInversaMalla : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H J W V : Matrix ι ι ℝ} {h M C R : ℝ},
    MallaInv H J h M C → 0 ≤ R → Filas (W - pasoInv h H) (R*h^2) →
    Filas (V - pasoInv h H) (R*h^2) → 6*costeT M C R*h ≤ 1/2 →
    ∀ (p : ℕ) (e : ℝ), Entradas (W-V) (e*h^(p+2)) →
    ∃ X : Matrix ι ι ℝ, X*W = 1 ∧ W*X = 1 ∧ Filas X (2*costeD M) ∧
      ∀ i j, |(X - aproximanteMatriz V (pasoInv h J) p) i j / h| ≤
        2*costeD M * (costeT M C R * (6*costeT M C R)^p + e * (2*costeD M)) * h^(p+1)

end
end ReinasGanancia
