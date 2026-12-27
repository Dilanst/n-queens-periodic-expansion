import ReinasTaylor.EnunciadosCampo
namespace ReinasTaylor
open Set

/-- Condición de una pieza del artículo. Cota de los módulos y
Lipschitz solo en la derivada más alta. -/
def Trazas (a b : ℝ) : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, B, f => Cero a b B f
  | p+1, B, f => (∀ x ∈ Icc a b, |f x| ≤ B) ∧
      ∃ g, Deriva a b f g ∧ Trazas a b p B g

def LeyLip : Prop :=
  ∀ {a b B : ℝ} {f g : ℝ → ℝ},
    Deriva a b f g → (∀ x ∈ Icc a b, |g x| ≤ B) → Lip a b B f

def LeyTraza : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, Trazas a b p B f → Suave a b p B f

def LeyCadena : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, Suave a b p B f →
    ∃ H : Campos, H 0 = f ∧ (∀ i : ℕ, i < p → Deriva a b (H i) (H (i+1))) ∧
      Lip a b B (H p)

end ReinasTaylor
