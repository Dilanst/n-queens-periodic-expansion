import ReinasExistencia.EnunciadosTablero
import ReinasExistencia.EnunciadosInicio
import ReinasExistencia.EnunciadosFibras
import ReinasExistencia.EnunciadosCola

namespace ReinasExistencia
open ReinasAnaliticas Finset
noncomputable section
open scoped Classical

/-- Se admiten historias paradas antes de T, prolongadas por un hijo único.
Una historia con cero terminaciones puede pertenecer al conjunto excepcional. -/
structure Recorrido (n : ℕ) where
  ι : Type
  T : ℕ
  s : ℕ → Finset ι
  padre : ℕ → ι → ι
  π : Equiv.Perm (Fin n) → ι
  p : ℝ
  P : ℕ → ι → ℝ
  H : ι → Prop
  cubre : ∀ x, Legal x → π x ∈ s T
  sube : ∀ t < T, ∀ j ∈ s (t+1), padre t j ∈ s t
  origen : (∑ i ∈ s 0, Real.exp (P 0 i - p)) = 1

def fila {n : ℕ} (r : Recorrido n) (t : ℕ) (i : r.ι) : ℝ :=
  ∑ j ∈ (r.s (t+1)).filter (fun j => r.padre t j = i),
    Real.exp (r.P (t+1) j - r.P t i)

def excepcion {n : ℕ} (r : Recorrido n) : ℝ :=
  ∑ i ∈ r.s r.T, if r.H i then 0 else Real.exp (r.P r.T i - r.p)

def llegada {n : ℕ} (r : Recorrido n) (i : r.ι) : ℝ :=
  masa r.π i * Real.exp (-r.P r.T i)

structure Control {n : ℕ} (r : Recorrido n) (δ η b : ℝ) : Prop where
  filas : ∀ t < r.T, ∀ i ∈ r.s t, |fila r t i - 1| ≤ δ / (2 * ((r.T:ℝ)+1))
  buenas : ∀ i ∈ r.s r.T, r.H i → |llegada r i - 1| ≤ δ
  rara : excepcion r ≤ η
  malas : ∀ i ∈ r.s r.T, ¬ r.H i → llegada r i ≤ Real.exp b

/-- Las cotas son por padre y por llegada, sin incluir una cota del error de Q. -/
def Local (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K →
    ∃ (C A c : ℝ) (b : ℕ → ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧
      (∀ ε : ℝ, 0 < ε → ∃ N' : ℕ, ∀ n ≥ N', b n ≤ ε * (n:ℝ)) ∧
      ∀ n : ℕ, N ≤ n → 0 < n → ∃ r : Recorrido n,
        Control r (C/(n:ℝ)^(K+1)) (A * Real.exp (-c*(n:ℝ))) (b n) ∧
        |r.p - ℓ n - parcial u K n| ≤ C/(n:ℝ)^(K+1)

def LeyFinita : Prop :=
  ∀ {n : ℕ} (r : Recorrido n) {δ η b ε : ℝ}, Control r δ η b →
    0 ≤ ε → ε ≤ 1/8 → δ ≤ ε → η*(1+Real.exp b) ≤ ε →
    0 < Q n ∧ |Real.log (Q n) - r.p| ≤ 8*ε

def LeyTransferencia : Prop :=
  ∀ (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Local ℓ u →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ Transferencia (residuoLog Q ℓ) u

def LeyReinas : Prop :=
  ∀ (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Local ℓ u → Eliminable u →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
    ∃ A : ℕ → ℕ → ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Corte (u j) (A j) p) ∧
      Desarrollo (residuoLog Q ℓ) (Diagonal A) ∧
      (∀ a, Desarrollo (residuoLog Q ℓ) a → ∀ j : ℕ, 1 ≤ j → a j = Diagonal A j) ∧
      ∀ t : ℕ → ℝ, (∀ j : ℕ, 1 ≤ j → Plano (u j) (t j)) →
        ∀ n, Diagonal A 1 n = t 1 ∧ Diagonal A 2 n = t 2 ∧
          Diagonal A 3 n = A 1 2 n + t 3

end
end ReinasExistencia
