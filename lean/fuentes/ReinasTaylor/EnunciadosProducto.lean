import ReinasTaylor.Base
namespace ReinasTaylor
open Set

def LeyProducto : Prop :=
  ∀ {a b x u v : ℝ} {f g : ℝ → ℝ}, Pend a b f x u → Pend a b g x v →
    Pend a b (fun y => f y * g y) x (u * g x + f x * v)

def LeyAfin : Prop :=
  ∀ {a b c d x u s t : ℝ} {f : ℝ → ℝ},
    (∀ y ∈ Icc a b, s*y+t ∈ Icc c d) →
    Pend c d f (s*x+t) u → Pend a b (fun y => f (s*y+t)) x (s*u)

end ReinasTaylor
