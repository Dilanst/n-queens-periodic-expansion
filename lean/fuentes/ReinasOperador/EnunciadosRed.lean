import ReinasExistencia.EnunciadosFibras

namespace ReinasOperador
open ReinasExistencia Finset
noncomputable section

def LeyProdCota : Prop :=
  ∀ {β : Type} (s : Finset β) (f : β → ℝ) {B : ℝ}, 0 ≤ B →
    (∀ k ∈ s, |f k| ≤ B) → |∏ k ∈ s, f k| ≤ B^s.card

def LeyProdCambio : Prop :=
  ∀ {β : Type} (s : Finset β) (f g : β → ℝ) {B ε : ℝ}, 1 ≤ B → 0 ≤ ε →
    (∀ k ∈ s, |f k| ≤ B ∧ |g k| ≤ B ∧ |f k - g k| ≤ ε) →
    |(∏ k ∈ s, f k) - ∏ k ∈ s, g k| ≤ (2*B)^s.card * ε

variable {ι : ℕ → Type} {β : Type}
def red (s : Finset β) (w : ∀ n, ι n → ℝ) (f : ∀ n, ι n → β → ℝ) (n : ℕ) (i : ι n) :=
  w n i * ∏ k ∈ s, f n i k

structure RedAcotada (S : ∀ n, Finset (ι n)) (s : Finset β) (w : ∀ n, ι n → ℝ)
    (f g : ∀ n, ι n → β → ℝ) (d p N : ℕ) (L A B C : ℝ) : Prop where
  hL : 0 ≤ L
  hA : 0 ≤ A
  hB : 1 ≤ B
  hC : 0 ≤ C
  tam : ∀ n ≥ N, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d
  entrada : ∀ n ≥ N, 0 < n → ∀ i ∈ S n, |w n i| ≤ A ∧
    ∀ k ∈ s, |f n i k| ≤ B ∧ |g n i k| ≤ B ∧
      |f n i k - g n i k| ≤ C/(n:ℝ)^(p+1)

def LeyErrorRed : Prop :=
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {s : Finset β}
    {w : ∀ n, ι n → ℝ} {f g : ∀ n, ι n → β → ℝ} {d p N : ℕ} {L A B C : ℝ},
    RedAcotada S s w f g d p N L A B C →
    ∀ n ≥ N, 0 < n →
      |normalizada S d (red s w f) n - normalizada S d (red s w g) n| ≤
        L*(A*((2*B)^s.card*C))/(n:ℝ)^(p+1)

def LeyCorteRed : Prop :=
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {s : Finset β}
    {w : ∀ n, ι n → ℝ} {f g : ∀ n, ι n → β → ℝ} {d p N : ℕ} {L A B C : ℝ},
    RedAcotada S s w f g d p N L A B C → ∀ a,
      Corte (normalizada S d (red s w g)) a p → Corte (normalizada S d (red s w f)) a p

def LeyArbolRed : Prop :=
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {s : Finset β}
    {w : ∀ n, ι n → ℝ} {f g : ∀ n, ι n → β → ℝ} {d p N : ℕ} {L A B C : ℝ},
    RedAcotada S s w f g d p N L A B C → ∀ r,
    Arbol r p (normalizada S d (red s w g)) →
    ∃ a, Corte (normalizada S d (red s w f)) a p

end
end ReinasOperador
