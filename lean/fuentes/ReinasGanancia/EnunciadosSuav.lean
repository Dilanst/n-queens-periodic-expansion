import ReinasGanancia.Enunciados

namespace ReinasGanancia

def LeyPrimitivaGlobal : Prop :=
  ∀ {B : ℝ} {f : ℝ → ℝ}, Entera B f → ∃ F, Global F f

def LeySuavGlobalLip : Prop :=
  ∀ {B : ℝ} {F f : ℝ → ℝ}, Global F f → (∀ x, |f x| ≤ B) →
    ∀ x y, |F y - F x| ≤ B * |y-x|

/-- Media a la derecha en un tramo de ancho h. -/
noncomputable def SuavCociente (h : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (F (x+h) - F x) / h

/-- El módulo de la nueva derivada y las dos cotas de la media conservan B.
Sólo la cota de Lipschitz de la derivada depende del ancho. -/
def LeySuavMedia : Prop :=
  ∀ {B h : ℝ} {P f : ℝ → ℝ}, Entera B f → Global P f → 0 < h →
    let F := SuavCociente h P
    let G := SuavCociente h f
    Entera B F ∧ Global F G ∧ (∀ x, |G x| ≤ B) ∧
      Entera (B + 2*B/h) G ∧ ∀ x, |F x - f x| ≤ B*h

end ReinasGanancia
