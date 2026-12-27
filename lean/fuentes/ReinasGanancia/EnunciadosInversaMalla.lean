import ReinasGanancia.EnunciadosInversa

namespace ReinasGanancia
open ReinasExistencia Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Filas (A : Matrix ι ι ℝ) (B : ℝ) : Prop := ∀ i, (∑ j, |A i j|) ≤ B
def Columnas (A : Matrix ι ι ℝ) (B : ℝ) : Prop := ∀ j, (∑ i, |A i j|) ≤ B
def Entradas (A : Matrix ι ι ℝ) (B : ℝ) : Prop := ∀ i j, |A i j| ≤ B
def pasoInv (h : ℝ) (A : Matrix ι ι ℝ) := (1 : Matrix ι ι ℝ) + h • A
def costeD (M : ℝ) := 1 + 6*M
def costeT (M C R : ℝ) := C + R * costeD M

/-- Las etiquetas físicas son una familia finita. El coste C corresponde
a la regla de cuadratura de H por J, antes de multiplicar de nuevo por h. -/
structure MallaInv (H J : Matrix ι ι ℝ) (h M C : ℝ) : Prop where
  positivo : 0 < h
  tam : (Fintype.card ι:ℝ) * h ≤ 6
  mayor : 0 ≤ M
  coste : 0 ≤ C
  cota : Entradas J M
  simH : ∀ i j, H i j = H j i
  simJ : ∀ i j, J i j = J j i
  cuadratura : ∀ i j, |h*(H*J) i j + (J i j + H i j)| ≤ C*h

def muestraInv {α : Type} (e : ι → α) (F : α → α → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => F (e i) (e j)

def LeyMuestreoInv : Prop :=
  ∀ {ι α E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] (N : Nucleo α E)
    {R : (α → ℝ) → E → Prop} (e : ι → α) {h M C : ℝ}, Secciones N R →
    0 < h → (Fintype.card ι:ℝ) * h ≤ 6 → 0 ≤ M → 0 ≤ C →
    (∀ i j, |N.J (e i) (e j)| ≤ M) →
    (∀ i j, |h * (∑ k, N.H (e i) (e k) * N.J (e k) (e j)) -
        N.q (N.c (e i)) (-(N.L (N.c (e j))))| ≤ C*h) →
    MallaInv (muestraInv e N.H) (muestraInv e N.J) h M C

def ControlDefecto (T : Matrix ι ι ℝ) (A h : ℝ) : Prop :=
  Entradas T (A*h^2) ∧ Filas T (6*A*h) ∧ Columnas T (6*A*h)

def LeyDefectoDoble : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H J W : Matrix ι ι ℝ} {h M C R : ℝ},
    MallaInv H J h M C → 0 ≤ R → Filas (W - pasoInv h H) (R*h^2) →
    Filas (pasoInv h J) (costeD M) ∧ Columnas (pasoInv h J) (costeD M) ∧
    ControlDefecto (defectoMatriz W (pasoInv h J)) (costeT M C R) h ∧
    ControlDefecto (defectoMatriz (pasoInv h J) W) (costeT M C R) h

end
end ReinasGanancia
