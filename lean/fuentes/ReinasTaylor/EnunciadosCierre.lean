import ReinasTaylor.EnunciadosGanancia
import ReinasTaylor.EnunciadosMargenes
namespace ReinasTaylor
open Set
noncomputable section

/-- Términos de la nueva derivada. Se admite sumar con los signos en
el integrando o en el peso fijo antes de aplicar la cota. -/
inductive Aporte (a b : ℝ) : ℝ → (ℝ → ℝ) → Prop where
  | extremo {B : ℝ} {f : ℝ → ℝ} (h : Cero a b B f) : Aporte a b B f
  | interior {l r B U V S W : ℝ} {u v w : ℝ → ℝ} {g G : Peso}
      (hb : 0 ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V) (hs : 0 ≤ S) (hw : 0 ≤ W)
      (us : Lip a b S u) (vs : Lip a b S v)
      (an : ∀ x ∈ Icc a b, u x ∈ Icc l r ∧ v x ∈ Icc l r ∧ |v x-u x| ≤ W)
      (cw : ∀ t ∈ Icc l r, |w t| ≤ B)
      (cg : ∀ x ∈ Icc a b, ∀ t ∈ Icc l r, |g x t| ≤ U)
      (lg : ∀ t ∈ Icc l r, Lip a b V (fun x => g x t))
      (dg : ∀ x ∈ Icc a b, Deriva l r (G x) (fun t => w t * g x t)) :
        Aporte a b (B*U*W + B*V*W + 2*B*U*S) (fun x => G x (v x) - G x (u x))
  | suma {B C : ℝ} {f g : ℝ → ℝ} (hf : Aporte a b B f) (hg : Aporte a b C g) :
        Aporte a b (B+C) (fun x => f x + g x)
  | mayor {B C : ℝ} {f : ℝ → ℝ} (hf : Aporte a b B f) (h : B ≤ C) : Aporte a b C f

/-- En la derivada anterior se requieren aproximaciones uniformes por
funciones con una derivada más, descompuesta en extremos e interiores. -/
def Anterior (a b B : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => (∀ x ∈ Icc a b, |f x| ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ F G : ℝ → ℝ, Deriva a b F G ∧ Aporte a b B G ∧
        ∀ x ∈ Icc a b, |F x - f x| ≤ ε
  | p+1, f => (∀ x ∈ Icc a b, |f x| ≤ B) ∧
      ∃ g : ℝ → ℝ, Deriva a b f g ∧ Anterior a b B p g

def LeyAporte : Prop :=
  ∀ {a b B : ℝ} {f : ℝ → ℝ}, Aporte a b B f → Cero a b B f

def LeyAnterior : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, 0 ≤ B → Anterior a b B p f → Trazas a b (p+1) (2*B) f

def LeyAnteriorMargen : Prop :=
  ∀ {a b B S U : ℝ} {p : ℕ} {f I : ℝ → ℝ} {s t σ : ℝ}, 0 ≤ B → |s| ≤ S →
    (∃ l r : ℝ, Anterior l r B p I ∧ Separado l r U (fun x => I x + σ) ∧
      (∀ x ∈ Icc l r, f x = (I x + σ)⁻¹) ∧ (∀ y ∈ Icc a b, s*y+t ∈ Icc l r)) →
      Margen a b (p+1) (2*B) S U f I s t σ

end
end ReinasTaylor
