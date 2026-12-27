import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Int.Interval

/-! Enunciado propio, escrito desde el artículo y sin importar nada del proyecto. Las diagonales de diferencia
son i-j ∈ (-n,n) y las de suma i+j ∈ [0,2n-1). -/
namespace Elemental
open Finset
noncomputable section

/-- Colocaciones de n reinas: una columna por fila, sin repetir columna, diferencia ni suma. -/
def Correcta {n : ℕ} (x : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j → x i ≠ x j ∧ (i:ℤ) - x i ≠ (j:ℤ) - x j ∧ (i:ℤ) + x i ≠ (j:ℤ) + x j

instance {n : ℕ} (x : Fin n → Fin n) : Decidable (Correcta x) := by unfold Correcta; infer_instance

def cuenta (n : ℕ) : ℕ := (univ.filter fun x : Fin n → Fin n => Correcta x).card

/-- Las líneas del tablero: filas, columnas, diferencias y sumas. -/
abbrev Linea (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ ({d : ℤ // d ∈ Ioo (-(n:ℤ)) n} ⊕ {a : ℤ // a ∈ Ico (0:ℤ) (2*n-1)})

def toca {n : ℕ} : Linea n → Fin n → Fin n → Prop
  | .inl (.inl r), i, _ => r = i
  | .inl (.inr c), _, j => c = j
  | .inr (.inl d), i, j => (i:ℤ) - j = d.1
  | .inr (.inr a), i, j => (i:ℤ) + j = a.1

open Classical in
/-- Masa de las casillas de una línea. -/
def masa {n : ℕ} (p : Fin n → Fin n → ℝ) (f : Linea n) : ℝ := ∑ i, ∑ j, if toca f i j then p i j else 0

/-- Vacancia de una oblicua. -/
def vac {n : ℕ} (p : Fin n → Fin n → ℝ)
    (o : {d : ℤ // d ∈ Ioo (-(n:ℤ)) n} ⊕ {a : ℤ // a ∈ Ico (0:ℤ) (2*n-1)}) : ℝ := 1 - masa p (.inr o)

structure Admisible {n : ℕ} (p : Fin n → Fin n → ℝ) : Prop where
  caja : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1/4
  ejes : ∀ e, masa p (.inl e) = 1
  oblicuas : ∀ o, 0 ≤ vac p o

/-- La entropía H_n. -/
def H {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (-(p i j) * Real.log (p i j) + 3 * (1 - p i j) * Real.log (1 - p i j)) -
    ∑ o, vac p o * Real.log (vac p o)

/-- El maximizador canónico. -/
def Maximo {n : ℕ} (p : Fin n → Fin n → ℝ) : Prop :=
  Admisible p ∧ ∀ q : Fin n → Fin n → ℝ, Admisible q → H q ≤ H p

def g {n : ℕ} (p : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := p i j * (1 - p i j) / (1 - 4 * p i j)

open Classical in
/-- S_n = diag(0,0,h_D,h_A) + Aᵀ diag(g) A. -/
def S {n : ℕ} (p : Fin n → Fin n → ℝ) : Matrix (Linea n) (Linea n) ℝ := Matrix.of fun f f' =>
  (if f = f' then (match f with | .inl _ => 0 | .inr o => vac p o) else 0) +
    ∑ i, ∑ j, (if toca f i j then 1 else 0) * g p i j * (if toca f' i j then 1 else 0)

open Classical in
/-- Producto de los valores propios no nulos de una matriz simétrica. -/
def pdet {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  if h : M.IsHermitian then ∏ i, (if h.eigenvalues i = 0 then 1 else h.eigenvalues i) else 0

def Lcorr {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ :=
  -(1/2) * ∑ i, ∑ j, (Real.log (1 - 4 * p i j) - 4 * Real.log (1 - p i j))

/-- ℓ_n = H_n(π) + L_n − ½ log pdet S_n + ½ log(4πn). -/
def ell (n : ℕ) (p : Fin n → Fin n → ℝ) : ℝ :=
  H p + Lcorr p - 1/2 * Real.log (pdet (S p)) + 1/2 * Real.log (4 * Real.pi * n)

/-- El teorema, tal como lo dice el artículo: para los tamaños grandes hay colocaciones y un único maximizador,
y log Q(n) = ℓ_n + c₁/n + c₂/n² + o(1/n²) con ℓ_n evaluado en él. -/
def Enunciado : Prop :=
  (∃ N, ∀ n ≥ N, 0 < cuenta n) ∧ (∃ N, ∀ n ≥ N, ∃! p : Fin n → Fin n → ℝ, Maximo p) ∧
  ∃! c : ℝ × ℝ, ∀ p : (n : ℕ) → Fin n → Fin n → ℝ, (∃ N, ∀ n ≥ N, Maximo (p n)) →
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |Real.log (cuenta n) - (ell n (p n) + c.1/n + c.2/n^2)| ≤ ε/(n:ℝ)^2

end
end Elemental
