import ReinasGanancia.Base
namespace ReinasGanancia
open ReinasTaylor Set

def LeyExtension : Prop :=
  ∀ {l r B : ℝ} {f : ℝ → ℝ}, l ≤ r → Cero l r B f →
    ∃ F, Entera B F ∧ ∀ x ∈ Icc l r, F x = f x

def LeySuaviza : Prop :=
  ∀ {B : ℝ} {f : ℝ → ℝ}, Entera B f → ∀ ε : ℝ, 0 < ε →
    ∃ F G, Lisa B F G ∧ ∀ x : ℝ, |F x - f x| ≤ ε

def LeyLeibniz : Prop :=
  ∀ {a b l r : ℝ} {F G : Peso} {u v du dv I J : ℝ → ℝ},
    Rect a b l r F G → Deriva a b u du → Deriva a b v dv →
    (∀ x ∈ Icc a b, u x ∈ Icc l r ∧ v x ∈ Icc l r) →
    (∀ x ∈ Icc a b, Area (u x) (v x) (F x) (I x)) →
    (∀ x ∈ Icc a b, Area (u x) (v x) (G x) (J x)) →
    Deriva a b I (fun x => J x + dv x * F x (v x) - du x * F x (u x))

def LeyPrimitivaArea : Prop :=
  ∀ {l r u v : ℝ} {F f : ℝ → ℝ}, Deriva l r F f → u ∈ Icc l r → v ∈ Icc l r →
    Area u v f (F v - F u)

def LeyUnicaArea : Prop :=
  ∀ {u v : ℝ} {f : ℝ → ℝ} {x y : ℝ}, Area u v f x → Area u v f y → x = y

end ReinasGanancia
