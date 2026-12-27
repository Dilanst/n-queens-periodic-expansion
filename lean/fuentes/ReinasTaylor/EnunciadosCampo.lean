import ReinasTaylor.EnunciadosPrimitiva
namespace ReinasTaylor
open Set

/-- Un mismo mayorante para el módulo de cada derivada hasta orden p
y su constante de Lipschitz en una pieza cerrada por sus trazas. -/
def Cero (a b B : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ B ∧ (∀ x ∈ Icc a b, |f x| ≤ B) ∧ Lip a b B f

def Suave (a b : ℝ) : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, B, f => Cero a b B f
  | p+1, B, f => Cero a b B f ∧ ∃ g, Deriva a b f g ∧ Suave a b p B g

def LeyAumenta : Prop :=
  ∀ {a b B C : ℝ} {p : ℕ} {f : ℝ → ℝ}, Suave a b p B f → B ≤ C → Suave a b p C f

def LeySumaSuave : Prop :=
  ∀ {a b B C : ℝ} {p : ℕ} {f g : ℝ → ℝ}, Suave a b p B f → Suave a b p C g →
    Suave a b p (B+C) (fun y => f y + g y)

def LeyProductoSuave : Prop :=
  ∀ {a b B C : ℝ} {p : ℕ} {f g : ℝ → ℝ}, Suave a b p B f → Suave a b p C g →
    Suave a b p (2^(p+1)*B*C) (fun y => f y * g y)

def LeyAfinSuave : Prop :=
  ∀ {a b c d B s t S : ℝ} {p : ℕ} {f : ℝ → ℝ},
    Suave c d p B f → 1 ≤ S → |s| ≤ S →
    (∀ y ∈ Icc a b, s*y+t ∈ Icc c d) →
    Suave a b p (S^(p+1)*B) (fun y => f (s*y+t))

def LeyRegular : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, a ≤ b → Suave a b p B f →
    ∃ F : Campos, F 0 a = 0 ∧ F 1 = f ∧ Regular p a b B F

end ReinasTaylor
