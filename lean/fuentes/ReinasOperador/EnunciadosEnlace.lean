import ReinasOperador.EnunciadosTablero
import ReinasOperador.EnunciadosRed
import ReinasOperador.EnunciadosCadenas

namespace ReinasOperador
open ReinasExistencia ReinasGanancia
noncomputable section

def precioLista (B : ℝ) (s : ListaCampo) : ℝ :=
  (s.map (fun t => B*(6*B)^(t.2.length-1))).sum
def techo (p : ℕ) (B C : ℝ) := max 1 (C + precioLista B (listaCampo p))

def LeyLista : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {h B : ℝ} {E G J : Matrix ι ι ℝ},
    0 ≤ h → (Fintype.card ι:ℝ)*h ≤ 6 → 0 ≤ B →
    Entradas E B → Entradas G B → Entradas J B →
    ∀ {s : ListaCampo} {d : ℕ}, Longitudes s d →
    Entradas (sumaCampo h E G J s) (precioLista B s)

/-- Se permite que los espacios de índices y la pareja de extremos dependan
de la configuración. El número de letras y las cotas son uniformes. -/
structure Enlace (n p : ℕ) (B C u v : ℝ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  i : ι
  j : ι
  E : Matrix ι ι ℝ
  F : Matrix ι ι ℝ
  G : Matrix ι ι ℝ
  J : Matrix ι ι ℝ
  X : Matrix ι ι ℝ
  T : ℝ
  D : ℝ
  a : ℝ
  e : ℝ
  tam : (Fintype.card ι:ℝ)*(1/(n:ℝ)) ≤ 6
  hE : Entradas E B
  hG : Entradas G B
  hJ : Entradas J B
  inversa : X * pasoInv (1/n) F = 1
  transf : Conclusion J F G (1/n) T D a e p
  cota : costeCampo T D a e p ≤ C
  exacta : u = (pasoInv (1/n) E - X) i j / (1/n)
  corta : v = sumaCampo (1/n) E G J (listaCampo p) i j

def LeyEnlace : Prop :=
  ∀ {n p : ℕ} {B C u v : ℝ}, 0 < n → 0 ≤ B → 0 ≤ C → Nonempty (Enlace n p B C u v) →
    |u| ≤ techo p B C ∧ |v| ≤ techo p B C ∧ |u-v| ≤ C/(n:ℝ)^(p+1)

def LeyTraslado : Prop :=
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {s : Finset β}
    {w : ∀ n, ι n → ℝ} {f g : ∀ n, ι n → β → ℝ} {d p N : ℕ} {L A B C : ℝ},
    0 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ C →
    (∀ n ≥ N, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n ≥ N, 0 < n → ∀ i ∈ S n, |w n i| ≤ A ∧
      ∀ k ∈ s, Nonempty (Enlace n p B C (f n i k) (g n i k))) →
    RedAcotada S s w f g d p N L A (techo p B C) C ∧
    ∀ r, Arbol r p (normalizada S d (red s w g)) →
      ∃ a, Corte (normalizada S d (red s w f)) a p
end
end ReinasOperador
