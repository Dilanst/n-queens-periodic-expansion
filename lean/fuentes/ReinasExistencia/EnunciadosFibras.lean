import ReinasExistencia.EnunciadosDiagonal

namespace ReinasExistencia
open ReinasAnaliticas Finset
noncomputable section

/-- Cada nodo elimina una coordenada. Solo se piden p-i grados a la rama
que entra multiplicada por n^(-i). Las hojas son secuencias periódicas. -/
inductive Arbol : ℕ → ℕ → (ℕ → ℝ) → Prop where
  | hoja {p : ℕ} {f : ℕ → ℝ} (h : Ciclica f) : Arbol 0 p f
  | paso {d p : ℕ} {f : ℕ → ℝ} (g : ℕ → ℕ → ℝ)
      (aprox : ErrorO (p+1) (fun n => f n - sumaMalla g p n))
      (hijos : ∀ i : ℕ, i ≤ p → Arbol d (p-i) (g i)) : Arbol (d+1) p f

def Eliminable (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, ∃ d, Arbol d p (u j)

/-- Los índices pueden variar con el tamaño. La normalización contiene
las d coordenadas que quedan después de integrar una fibra. -/
def normalizada {ι : ℕ → Type} (S : ∀ n, Finset (ι n))
    (d : ℕ) (F : ∀ n, ι n → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ S n, F n i) / (n:ℝ)^d

def LeyFibras : Prop :=
  ∀ {ι : ℕ → Type} (S : ∀ n, Finset (ι n)) (d p N : ℕ) (C L : ℝ)
    (F : ∀ n, ι n → ℝ) (G : ℕ → ∀ n, ι n → ℝ), 0 ≤ C → 0 ≤ L →
    (∀ n : ℕ, N ≤ n → 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n : ℕ, N ≤ n → 0 < n → ∀ i ∈ S n,
      |F n i - ∑ a ∈ range (p+1), G a n i / (n:ℝ)^a| ≤ C / (n:ℝ)^(p+1)) →
    ∀ n : ℕ, N ≤ n → 0 < n →
      |normalizada S d F n - sumaMalla (fun a => normalizada S d (G a)) p n|
        ≤ L*C / (n:ℝ)^(p+1)

def LeyArbol : Prop :=
  ∀ {d p : ℕ} {f : ℕ → ℝ}, Arbol d p f → ∃ A, Corte f A p

def LeyEliminacion : Prop :=
  ∀ u : ℕ → ℕ → ℝ, Eliminable u → Mallas u

/-- Admite directamente una expansión de fibra interna. No se exige
ninguna compatibilidad entre recortes de dos precisiones. -/
def LeyNodo : Prop :=
  ∀ {ι : ℕ → Type} (S : ∀ n, Finset (ι n)) (d p N : ℕ) (C L : ℝ)
    (F : ∀ n, ι n → ℝ) (G : ℕ → ∀ n, ι n → ℝ), 0 ≤ C → 0 ≤ L →
    (∀ n : ℕ, N ≤ n → 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n : ℕ, N ≤ n → 0 < n → ∀ i ∈ S n,
      |F n i - ∑ a ∈ range (p+1), G a n i / (n:ℝ)^a| ≤ C / (n:ℝ)^(p+1)) →
    (∀ a : ℕ, a ≤ p → Arbol d (p-a) (normalizada S d (G a))) →
    Arbol (d+1) p (normalizada S d F)

end
end ReinasExistencia
