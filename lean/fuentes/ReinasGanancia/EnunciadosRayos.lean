import ReinasGanancia.EnunciadosRed

namespace ReinasGanancia
open Set

def LeyRayoMin : Prop :=
  ∀ {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}, 0 < m → Limpio (12*m) a b →
    Rayo m u → Rayo m v →
    ∃ w : ℝ → ℝ, Rayo m w ∧ ∀ x ∈ Icc a b, w x = min (u x) (v x)

def LeyRayoMax : Prop :=
  ∀ {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}, 0 < m → Limpio (12*m) a b →
    Rayo m u → Rayo m v →
    ∃ w : ℝ → ℝ, Rayo m w ∧ ∀ x ∈ Icc a b, w x = max (u x) (v x)

end ReinasGanancia
