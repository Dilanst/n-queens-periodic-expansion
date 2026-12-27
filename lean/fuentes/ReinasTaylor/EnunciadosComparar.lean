import ReinasTaylor.Base
namespace ReinasTaylor
open Set

def LeyComparar : Prop :=
  ∀ {a b : ℝ} {f g : ℝ → ℝ}, a ≤ b → Deriva a b f g →
    (∀ x ∈ Icc a b, 0 ≤ g x) → f a ≤ f b

end ReinasTaylor
