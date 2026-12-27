import ReinasGanancia.EnunciadosCartas
namespace ReinasGanancia
open Set ReinasTaylor
noncomputable section

def Limpio (m : ℕ) (a b : ℝ) : Prop :=
  ∀ z : ℤ, (z:ℝ) ≤ (m:ℝ)*a ∨ (m:ℝ)*b ≤ (z:ℝ)

def Rayo (m : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ i j : ℤ, -2 ≤ i ∧ i ≤ 2 ∧ ∀ x : ℝ, 2*(m:ℝ)*u x = (m:ℝ)*i*x+j

def Antes (a b : ℝ) (u v : ℝ → ℝ) : Prop := ∀ x ∈ Icc a b, u x ≤ v x

structure Par (m : ℕ) (a b : ℝ) (u v : ℝ → ℝ) : Prop where
  ini : Rayo m u
  fin : Rayo m v
  le : Antes a b u v

def Borde (m : ℕ) (A : Peso) : Prop :=
  ∀ z : ℤ, ∃ w, Rayo m w ∧
   ((∀ x y : ℝ, y ≤ w x → (m:ℝ)*A x y ≤ z) ∧ (∀ x y : ℝ, w x ≤ y → (z:ℝ) ≤ m*A x y) ∨
    (∀ x y : ℝ, y ≤ w x → (z:ℝ) ≤ m*A x y) ∧ (∀ x y : ℝ, w x ≤ y → (m:ℝ)*A x y ≤ z))

def DentroZ (m : ℕ) (a b : ℝ) (u v : ℝ → ℝ) (A : Peso) (L R : ℤ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc (u x) (v x), (L:ℝ) ≤ m*A x y ∧ (m:ℝ)*A x y ≤ R

def LeyOrdenRayo : Prop :=
  ∀ {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}, 0 < m → Limpio (12*m) a b →
    Rayo m u → Rayo m v → Antes a b u v ∨ Antes a b v u

def LeyCajaRayos : Prop :=
  ∀ {m : ℕ} {a b : ℝ} {u v : ℝ → ℝ}, 0 < m → a ≤ b → Par m a b u v →
    ∃ s t l r, Caja a b u v s t l r

def LeyRefina : Prop :=
  ∀ {m : ℕ} {a b : ℝ} {A : Peso} {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop},
    0 < m → Limpio (12*m) a b → Borde m A →
    (∀ u w v, Par m a b u w → Par m a b w v → P u w → P w v → P u v) →
    ∀ {u v : ℝ → ℝ} {L R : ℤ}, L < R → Par m a b u v → DentroZ m a b u v A L R →
    (∀ c d, Par m a b c d → Antes a b u c → Antes a b d v →
       ∀ z : ℤ, L ≤ z → z < R → DentroZ m a b c d A z (z+1) → P c d) → P u v

end
end ReinasGanancia
