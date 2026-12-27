import ReinasExistencia.EnunciadosTransferencia

namespace ReinasExistencia
open ReinasAnaliticas Finset
open scoped Classical
noncomputable section

/-- Valor de un prefijo fijado sobre un conjunto concreto de filas. -/
def terminan {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin n) : ℝ :=
  ((soluciones n).filter (fun x => ∀ i ∈ I, x i = z i)).card

def PrefijosBuenos {n : ℕ} (r : Recorrido n) (δ : ℝ) : Prop :=
  ∀ i ∈ r.s r.T, r.H i →
    ∃ (I : Finset (Fin n)) (z : Fin n → Fin n), I.card = r.T ∧
      (∀ x, Legal x → (r.π x = i ↔ ∀ a ∈ I, x a = z a)) ∧
      0 < terminan I z ∧ |Real.log (terminan I z) - r.P r.T i| ≤ δ

/-- El mismo potencial a profundidad J se usa en la raíz y en todas las filas.
El orden J puede superar el que se desea conservar en el resultado. -/
abbrev Motor := (J n : ℕ) → Recorrido n

def Raiz (M : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (fun n => (M J n).p - ℓ n - parcial u J n)

def Rutas (M : Motor) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (J : ℕ) (C A c : ℝ) (b : ℕ → ℝ) (N : ℕ),
    K ≤ J ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∃ N' : ℕ, ∀ n ≥ N', b n ≤ ε * (n:ℝ)) ∧
    ∀ n : ℕ, N ≤ n → 0 < n →
      let r := M J n
      1 ≤ r.T ∧ r.T < n ∧
      (∀ t < r.T, ∀ i ∈ r.s t, 0 < fila r t i ∧
        |Real.log (fila r t i)| ≤ C/(n:ℝ)^(K+2)) ∧
      PrefijosBuenos r (C/(n:ℝ)^(K+1)) ∧
      excepcion r ≤ A * Real.exp (-c*(n:ℝ)) ∧
      ∀ i ∈ r.s r.T, ¬ r.H i → llegada r i ≤ Real.exp (b n)

/-- Retirar los términos extra solo en la raíz. -/
def LeyRetirada : Prop :=
  ∀ (M : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    Raiz M ℓ u → Mallas u → ∀ J K : ℕ, 1 ≤ K → K ≤ J →
    ErrorO (K+1) (fun n => (M J n).p - ℓ n - parcial u K n)

def LeyReduccion : Prop :=
  ∀ (M : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    Raiz M ℓ u → Rutas M → Mallas u → Local ℓ u

/-- La unicidad se enuncia en los órdenes positivos, sin fijar a 0.
No se permite detener el recorrido en la raíz. -/
def LeyOrdenFijo : Prop :=
  ∀ (M : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    Raiz M ℓ u → Rutas M → Eliminable u →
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
