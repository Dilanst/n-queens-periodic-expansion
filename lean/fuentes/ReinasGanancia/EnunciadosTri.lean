import ReinasGanancia.Enunciados
namespace ReinasGanancia
open Set ReinasTaylor
noncomputable section

/-- Las funciones de las tres rectas absorben la escala de y.
El argumento de cada una es y+i*x, y+j*x o y+k*x. -/
def tri (i j k : ℝ) (f g h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (y+i*x) * (g (y+j*x) * h (y+k*x))

def eje (s t x : ℝ) := s*x+t

structure Caja (a b : ℝ) (u v : ℝ → ℝ) (s t l r : ℝ) : Prop where
  hab : a ≤ b
  hlr : l ≤ r
  iz : ∃ c : ℝ, u = eje s c
  de : ∃ c : ℝ, v = eje t c
  bordes : ∀ x ∈ Icc a b, u x ∈ Icc l r ∧ v x ∈ Icc l r

def Suma (a b : ℝ) (u v : ℝ → ℝ) (F : Peso) (I : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, Area (u x) (v x) (F x) (I x)

def Lim (B : ℝ) (F : Peso) : Prop :=
  (∀ x, Entera B (F x)) ∧ ∀ y, Entera B (fun x => F x y)

def coste (i B : ℝ) := (1+|i|)*B
def costePar (i j B C : ℝ) := 2*coste i B*coste j C
def costeTri (i j k B C D : ℝ) := 2*coste i B*costePar j k C D

def LeyAcotaTri : Prop :=
  ∀ {i j k B C D : ℝ} {f g h : ℝ → ℝ}, Entera B f → Entera C g → Entera D h →
    Lim (costeTri i j k B C D) (tri i j k f g h)

def LeyInterior : Prop :=
  ∀ {a b l r s t i j k B C D : ℝ} {u v f g h I : ℝ → ℝ},
    Caja a b u v s t l r → (∀ x, |f x| ≤ B) → (∃ T, Entera T f) →
    Entera C g → Entera D h → Suma a b u v (tri i j k f g h) I →
    Cero a b (B * costePar (j-i) (k-i) C D * (r-l) +
      B * costePar (j-i) (k-i) C D * (r-l) +
      2*B * costePar (j-i) (k-i) C D * (|s+i|+|t+i|)) I

def LeyCeroTri : Prop :=
  ∀ {a b l r s t i j k B C D : ℝ} {u v : ℝ → ℝ},
    Caja a b u v s t l r → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f g h I, Entera B f → Entera C g → Entera D h →
      Suma a b u v (tri i j k f g h) I → Anterior a b M 0 I

end
end ReinasGanancia
