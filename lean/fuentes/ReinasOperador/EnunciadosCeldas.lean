import ReinasGanancia.EnunciadosInversaCeldas

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia
noncomputable section
open scoped Classical

/-- Las celdas que tocan un corte por cualquiera de sus extremos
también quedan fuera de la condición de Lipschitz. -/
def PorTramos (c : Fin 6 → Finset ℝ) (F : Fin 6 → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ j : Fin 6, ∀ a b : ℝ, a ≤ b → (∀ t ∈ c j, t ∉ Icc a b) → Lip a b L (F j)

structure Geometria {ι : Type} (s : ι → Fin 6) (l r z : ι → ℝ) (h : ℝ) : Prop where
  ancho : ∀ i, l i < r i ∧ r i - l i ≤ 2*h
  nodo : ∀ i, z i ∈ Icc (l i) (r i)
  separa : ∀ i j, s i = s j → i ≠ j → r i ≤ l j ∨ r j ≤ l i

/-- En una celda que contenga saltos sólo se utiliza la cota de la media.
En una celda Lipschitz la media es el incremento de una primitiva
en la coordenada normalizada. -/
def Media (f : ℝ → ℝ) (a b u : ℝ) : Prop :=
  (∀ D : ℝ, (∀ x ∈ Icc a b, |f x| ≤ D) → |u| ≤ D) ∧
  ∀ K : ℝ, Lip a b K f → Integral (fun t => f (a + (b-a)*t)) u

def Medias {ι : Type} [Fintype ι] (s : ι → Fin 6) (l r : ι → ℝ)
    (F : Fin 6 → ℝ → ℝ) (q h B : ℝ) : Prop :=
  ∃ (m : ℕ) (u : ι → ℝ) (v : Fin m → ℝ), m ≤ 2 ∧
    q = h * ((∑ i, u i) + ∑ j, v j) ∧ (∀ j, |v j| ≤ B) ∧
    ∀ i, Media (F (s i)) (l i) (r i) (u i)

def inciden {ι : Type} [Fintype ι] (s : ι → Fin 6) (l r : ι → ℝ)
    (j : Fin 6) (t : ℝ) : Finset ι :=
  Finset.univ.filter fun i => s i = j ∧ t ∈ Icc (l i) (r i)

def tocadas {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Fin 6) (l r : ι → ℝ)
    (c : Fin 6 → Finset ℝ) : Finset ι :=
  Finset.univ.biUnion fun j => (c j).biUnion (inciden s l r j)

def LeyDosCeldas : Prop :=
  ∀ {ι : Type} [Fintype ι] {s : ι → Fin 6} {l r z : ι → ℝ} {h : ℝ},
    Geometria s l r z h → ∀ j t, (inciden s l r j t).card ≤ 2

def LeyCincuenta : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Fin 6} {l r z : ι → ℝ}
    {h : ℝ} {c : Fin 6 → Finset ℝ} {m : ℕ}, Geometria s l r z h →
    (∀ j, (c j).card ≤ 4) → m ≤ 2 → (tocadas s l r c).card + m ≤ 50

def LeyCeldasInv : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Fin 6} {l r z : ι → ℝ}
    {F : Fin 6 → ℝ → ℝ} {c : Fin 6 → Finset ℝ} {q h L B : ℝ},
    Geometria s l r z h → (∀ j, (c j).card ≤ 4) → PorTramos c F L →
    (∀ j x, |F j x| ≤ B) → 0 ≤ L → Medias s l r F q h B →
    CeldasInv (fun i => F (s i) (z i)) q h L B 50

def LeyCuadraturaSeis : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Fin 6} {l r z : ι → ℝ}
    {F : Fin 6 → ℝ → ℝ} {c : Fin 6 → Finset ℝ} {q h L B : ℝ},
    0 < h → (Fintype.card ι:ℝ) * h ≤ 6 → Geometria s l r z h →
    (∀ j, (c j).card ≤ 4) → PorTramos c F L → (∀ j x, |F j x| ≤ B) →
    0 ≤ L → Medias s l r F q h B →
    |h * (∑ i, F (s i) (z i)) - q| ≤ (12*L + 100*B)*h

end
end ReinasOperador
