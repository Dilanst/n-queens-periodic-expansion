import ReinasGanancia.EnunciadosDerivaTres
namespace ReinasGanancia
open Set ReinasTaylor

def LeyPrecio : Prop :=
  ∀ {a b l r s t : ℝ} (i j k B C D : ℝ) {u v : ℝ → ℝ},
    Caja a b u v s t l r →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f g h df dg dh I, Lisa B f df → Lisa C g dg → Lisa D h dh →
      Suma a b u v (tri i j k f g h) I → ∃ G, Deriva a b I G ∧ Cero a b M G

def LeySustituye : Prop :=
  ∀ {a b l r s t i j k B C D ε : ℝ} {u v f g h F G H I J : ℝ → ℝ},
    Caja a b u v s t l r → Entera B f → Entera C g → Entera D h →
    Entera B F → Entera C G → Entera D H →
    (∀ x, |F x-f x| ≤ ε) → (∀ x, |G x-g x| ≤ ε) → (∀ x, |H x-h x| ≤ ε) →
    Suma a b u v (tri i j k f g h) I → Suma a b u v (tri i j k F G H) J →
    ∀ x ∈ Icc a b, |J x-I x| ≤ ε*((r-l)*(C*D+B*D+B*C))

end ReinasGanancia
