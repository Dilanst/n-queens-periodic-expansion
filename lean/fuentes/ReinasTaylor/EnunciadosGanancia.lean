import ReinasTaylor.EnunciadosIntegral
namespace ReinasTaylor
open Set
noncomputable section

/-- Se fija el argumento de la derivada de orden más alto (w).
No se necesita una constante Lipschitz de w. Las otras funciones pueden
tomarse prolongadas a una franja común. -/
def LeyFijo : Prop :=
  ∀ {a b l r B U V S W : ℝ} {u v w : ℝ → ℝ} {g G : Peso},
    0 ≤ B → 0 ≤ U → 0 ≤ V → 0 ≤ S → 0 ≤ W →
    Lip a b S u → Lip a b S v →
    (∀ x ∈ Icc a b, u x ∈ Icc l r ∧ v x ∈ Icc l r ∧ |v x - u x| ≤ W) →
    (∀ t ∈ Icc l r, |w t| ≤ B) →
    (∀ x ∈ Icc a b, ∀ t ∈ Icc l r, |g x t| ≤ U) →
    (∀ t ∈ Icc l r, Lip a b V (fun x => g x t)) →
    (∀ x ∈ Icc a b, Deriva l r (G x) (fun t => w t * g x t)) →
    Cero a b (B*U*W + B*V*W + 2*B*U*S) (fun x => G x (v x) - G x (u x))

/-- La aproximación uniforme solo se pide en la derivada anterior.
La derivada nueva no tiene que converger a priori. -/
def Aproxima (a b B : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ F G : ℝ → ℝ,
    Deriva a b F G ∧ Cero a b B G ∧ ∀ x ∈ Icc a b, |F x - f x| ≤ ε

def Toque (a b B : ℝ) (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  |v| ≤ B ∧ ∀ y ∈ Icc a b, |f y - f x - v*(y-x)| ≤ B*|y-x|^2

def Casi (a b B : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, |v| ≤ B ∧
    ∀ y ∈ Icc a b, |f y - f x - v*(y-x)| ≤ B*|y-x|^2 + ε

def LeySeleccion : Prop :=
  ∀ {a b B : ℝ} {f : ℝ → ℝ} {x : ℝ}, Casi a b B f x → ∃ v, Toque a b B f x v

def LeyToca : Prop :=
  ∀ {a b B : ℝ} {f : ℝ → ℝ}, Aproxima a b B f → ∀ x ∈ Icc a b, Casi a b B f x

def LeyPaso : Prop :=
  ∀ {a b B : ℝ} {f : ℝ → ℝ}, 0 ≤ B → (∀ x ∈ Icc a b, ∃ v, Toque a b B f x v) →
    ∃ g : ℝ → ℝ, Deriva a b f g ∧ Cero a b (2*B) g

def LeyGana : Prop :=
  ∀ {a b B : ℝ} {f : ℝ → ℝ}, Aproxima a b B f →
    ∃ g : ℝ → ℝ, Deriva a b f g ∧ Cero a b (2*B) g

end
end ReinasTaylor
