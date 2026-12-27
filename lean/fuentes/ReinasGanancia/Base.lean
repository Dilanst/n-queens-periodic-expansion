import ReinasTaylor.EnunciadosCierre
namespace ReinasGanancia
open ReinasTaylor Set
noncomputable section

def Entera (B : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ B ∧ (∀ x, |f x| ≤ B) ∧ ∀ x y, |f y - f x| ≤ B * |y-x|

def Global (f g : ℝ → ℝ) : Prop := ∀ l r : ℝ, Deriva l r f g

/-- El coste de continuidad de la derivada puede depender de la precisión. -/
def Lisa (B : ℝ) (f g : ℝ → ℝ) : Prop :=
  Entera B f ∧ Global f g ∧ (∀ x, |g x| ≤ B) ∧ ∃ L, Entera L g

/-- Intervalo orientado. No se divide por el ancho. -/
def Area (l r : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  Integral (fun t => (r-l)*f (l+(r-l)*t)) z

def Rect (a b l r : ℝ) (F G : Peso) : Prop :=
  a ≤ b ∧ l ≤ r ∧
  (∀ t ∈ Icc l r, Deriva a b (fun x => F x t) (fun x => G x t)) ∧
  ∃ M : ℝ, 0 ≤ M ∧
    (∀ t ∈ Icc l r, Lip a b M (fun x => G x t)) ∧
    (∀ t ∈ Icc l r, Lip a b M (fun x => F x t)) ∧
    (∀ x ∈ Icc a b, Lip l r M (F x))

end
end ReinasGanancia
