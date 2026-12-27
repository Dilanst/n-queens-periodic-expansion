import ReinasGanancia.EnunciadosNivel
import ReinasTaylor.EnunciadosFisica
import Mathlib.Tactic.FinCases

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia
noncomputable section

abbrev Linea := Fin 6 × ℝ

/-- Orden R, C, D par, D impar, A par, A impar.
La ecuación es ax * x + ay * y = etiqueta. -/
def ax (i : Fin 6) : ℝ := if i.val = 1 then 0 else 1
def ay (i : Fin 6) : ℝ := if i.val = 0 then 0 else if i.val = 2 ∨ i.val = 3 then -1 else 1
def omegaRC (i : Fin 6) : ℝ := if i.val = 0 then 1 else if i.val = 1 then -1 else 0
def detL (i j : Fin 6) : ℝ := ax i * ay j - ay i * ax j
def enlace (i j : Fin 6) : Prop :=
  detL i j ≠ 0 ∧ (i.val < 2 ∨ j.val < 2 ∨ i.val % 2 ≠ j.val % 2)
def proy (i j : Fin 6) : ℝ := omegaRC i * omegaRC j / 2

def recta (x : Linea) (j : Fin 6) : Seccion :=
  let d := detL x.1 j
  ⟨-ay x.1 / d, (ay j * x.2) / d, ax x.1 / d, (-ax j * x.2) / d⟩
def puntoX (L : Seccion) (z : ℝ) : ℝ := L.sx*z + L.tx
def puntoY (L : Seccion) (z : ℝ) : ℝ := L.sy*z + L.ty
def dentro (L : Seccion) (z : ℝ) : Prop :=
  puntoX L z ∈ Icc (0:ℝ) 1 ∧ puntoY L z ∈ Icc (0:ℝ) 1
def activo (x : Linea) (j : Fin 6) : Set ℝ :=
  {z | enlace x.1 j ∧ dentro (recta x j) z}

open scoped Classical in
def Hfis (P : Perfil) (x y : Linea) : ℝ :=
  (if y.2 ∈ activo x y.1 then ReinasTaylor.densidad P (recta x y.1) y.2 else 0)
    + proy x.1 y.1

def bordesH (x : Linea) (j : Fin 6) : Finset ℝ :=
  {sInf (activo x j), sSup (activo x j)}

def LeyRectas : Prop :=
  ∀ (x y : Linea), enlace x.1 y.1 →
    let L := recta x y.1
    ax x.1 * puntoX L y.2 + ay x.1 * puntoY L y.2 = x.2 ∧
    ax y.1 * puntoX L y.2 + ay y.1 * puntoY L y.2 = y.2

def LeyPendientes : Prop :=
  ∀ (x : Linea) (j : Fin 6), |(recta x j).sx| ≤ 1 ∧ |(recta x j).sy| ≤ 1 ∧ |proy x.1 j| ≤ 1/2
def LeySimetria : Prop := ∀ P x y, Hfis P x y = Hfis P y x
def LeyBordes : Prop :=
  ∀ (x : Linea) (j : Fin 6), (bordesH x j).card ≤ 2 ∧
    ∀ a b : ℝ, a ≤ b → (∀ t ∈ bordesH x j, t ∉ Icc a b) →
      ∀ z ∈ Icc a b, (z ∈ activo x j ↔ a ∈ activo x j)

def LeySeccionH : Prop := ∀ {P : Perfil}, Fisico P → ∃ M : ℝ, 0 ≤ M ∧
  (∀ x y, |Hfis P x y| ≤ M) ∧
  ∀ (x : Linea) (j : Fin 6) (a b : ℝ), a ≤ b →
    (∀ t ∈ bordesH x j, t ∉ Icc a b) → Lip a b M (fun z => Hfis P x (j,z))
end
end ReinasOperador
