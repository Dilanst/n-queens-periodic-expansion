import ReinasExistencia.EulerLocal

namespace ReinasTaylor
open Finset Set
noncomputable section

/-- Diferenciabilidad relativa al intervalo cerrado, incluida la
derivada de un solo lado en cada extremo. -/
def Pend (a b : ℝ) (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Icc a b, |y-x| ≤ δ →
    |f y - f x - d*(y-x)| ≤ ε * |y-x|

def Deriva (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, Pend a b f x (g x)

def Lip (a b L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x| ≤ L * |y-x|

abbrev Campos := ℕ → ℝ → ℝ

structure Regular (p : ℕ) (a b M : ℝ) (F : Campos) : Prop where
  noNeg : 0 ≤ M
  d : ∀ j : ℕ, j ≤ p → Deriva a b (F j) (F (j+1))
  l : Lip a b M (F (p+1))

def poli (F : Campos) (j r : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ range (r+1), F (j+k) x * (y-x)^k / (Nat.factorial k:ℝ)

def mon (r : ℕ) (x y : ℝ) : ℝ := (y-x)^r / (Nat.factorial r:ℝ)

def muestras (F : Campos) (t : ℝ) (n i j : ℕ) : ℝ := F j (t + (i:ℝ)/n)

end
end ReinasTaylor
