import ReinasGanancia.EnunciadosTri
namespace ReinasGanancia
open Set ReinasTaylor
noncomputable section

def LeyDerivaTres : Prop :=
  ∀ {a b l r s t i j k B C D : ℝ} {u v f g h df dg dh I : ℝ → ℝ},
    Caja a b u v s t l r → Lisa B f df → Lisa C g dg → Lisa D h dh →
    Suma a b u v (tri i j k f g h) I →
    ∃ X Y Z : ℝ → ℝ,
      Suma a b u v (tri i j k df g h) X ∧
      Suma a b u v (tri j i k dg f h) Y ∧
      Suma a b u v (tri k i j dh f g) Z ∧
      Deriva a b I (fun x => i*X x + j*Y x + k*Z x +
        t*tri i j k f g h x (v x) - s*tri i j k f g h x (u x))

def LeyProlonga : Prop :=
  ∀ {l r B C : ℝ} {f g : ℝ → ℝ}, l ≤ r → Cero l r B f → Deriva l r f g → Cero l r C g →
    ∃ M F G, Lisa M F G ∧ (∀ x ∈ Icc l r, F x = f x ∧ G x = g x)

end
end ReinasGanancia
