import ReinasGanancia.EnunciadosPrecio
namespace ReinasGanancia
open Set ReinasTaylor
noncomputable section

def Reg (a b : ℝ) (p : ℕ) (f : ℝ → ℝ) : Prop := ∃ B, Suave a b p B f

/-- La banda física puede ser un triángulo. Se admiten anchos orientados. -/
def Dentro (a b : ℝ) (u v : ℝ → ℝ) (i l r : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ z ∈ Icc (0:ℝ) 1, u x+(v x-u x)*z+i*x ∈ Icc l r

def Tira (a b : ℝ) (u v : ℝ → ℝ) (i : ℝ) (p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ l r, l ≤ r ∧ Dentro a b u v i l r ∧ Reg l r p f

def Igual (a b : ℝ) (u v : ℝ → ℝ) (i : ℝ) (F f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ z ∈ Icc (0:ℝ) 1,
    F (u x+(v x-u x)*z+i*x) = f (u x+(v x-u x)*z+i*x)

def LeyProyecta : Prop :=
  ∀ {p : ℕ} {a b i : ℝ} {u v f : ℝ → ℝ}, Tira a b u v i (p+1) f →
    ∃ M F G, Lisa M F G ∧ Igual a b u v i F f ∧ Tira a b u v i (p+1) F ∧
      Tira a b u v i p G

def LeyTri : Prop :=
  ∀ (p : ℕ) {a b l r s t i j k : ℝ} {u v f g h I : ℝ → ℝ},
    Caja a b u v s t l r →
    Tira a b u v i p f → Tira a b u v j p g → Tira a b u v k p h →
    Suma a b u v (tri i j k f g h) I → Reg a b (p+1) I

end
end ReinasGanancia
