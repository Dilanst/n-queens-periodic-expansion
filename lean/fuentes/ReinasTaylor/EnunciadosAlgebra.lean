import ReinasTaylor.EnunciadosComparar
import ReinasTaylor.EnunciadosProducto
import ReinasTaylor.EnunciadosTaylor
namespace ReinasTaylor
open Set

def LeyPoli : Prop :=
  ∀ a b : ℝ, ∀ F : Campos, ∀ (j r : ℕ) (x : ℝ),
    Deriva a b (poli F j (r+1) x) (poli F (j+1) r x)

def LeyMon : Prop :=
  ∀ a b : ℝ, ∀ (r : ℕ) (x : ℝ),
    Deriva a b (mon (r+1) x) (mon r x)

def LeyBarreras : Prop :=
  ∀ {a b : ℝ} {f g u v : ℝ → ℝ}, a ≤ b → Deriva a b f g → Deriva a b u v →
    (∀ x ∈ Icc a b, |g x| ≤ v x) → f a = 0 → u a = 0 → |f b| ≤ u b

end ReinasTaylor
