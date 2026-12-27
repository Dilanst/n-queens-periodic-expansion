import ReinasExistencia.EnunciadosFibras

namespace ReinasExistencia
open Finset
noncomputable section

/-- Inversa truncada de (exp(t)-1)/t. El primer peso es 1.
En una fibra de paso m/n, las potencias de m se absorben en los datos. -/
def PesosEuler (p : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, s ≤ p → (∑ j ∈ range (s+1), w j / (Nat.factorial (s-j+1):ℝ)) =
    if s = 0 then 1 else 0

def LeyPesosEuler : Prop := ∀ p : ℕ, ∃ w, PesosEuler p w

/-- Aproximación en una celda a n veces el incremento del campo j.
El dato F 1 es el peso de la suma. F 0 es una primitiva. -/
def celda (p n j : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (p-j+1), (F (j+k+1) / (Nat.factorial (k+1):ℝ)) / (n:ℝ)^k

def aplica (p n : ℕ) (w Z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (p+1), w j * Z j / (n:ℝ)^j

def carga (p : ℕ) (w : ℕ → ℝ) : ℝ := ∑ j ∈ range (p+1), |w j|

def LeyCancelaEuler : Prop :=
  ∀ {p n : ℕ} {w : ℕ → ℝ}, PesosEuler p w → 0 < n → ∀ F : ℕ → ℝ,
    aplica p n w (fun j => celda p n j F) = F 1

def LeyErrorCelda : Prop :=
  ∀ {p n : ℕ} {w : ℕ → ℝ} {C : ℝ} (F Z : ℕ → ℝ),
    PesosEuler p w → 0 < n →
    (∀ j : ℕ, j ≤ p → |Z j - celda p n j F| ≤ C / (n:ℝ)^(p-j+1)) →
    |aplica p n w Z - F 1| ≤ carga p w * C / (n:ℝ)^(p+1)

def TaylorLocal (p n m : ℕ) (C : ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i < m → ∀ j : ℕ, j ≤ p →
    |(n:ℝ) * (F (i+1) j - F i j) - celda p n j (F i)| ≤ C / (n:ℝ)^(p-j+1)

def LeyEulerFinita : Prop :=
  ∀ {p n m : ℕ} {w : ℕ → ℝ} {C : ℝ} (F : ℕ → ℕ → ℝ),
    PesosEuler p w → 0 < n → TaylorLocal p n m C F →
    |(∑ i ∈ range m, F i 1) / (n:ℝ) - aplica p n w (fun j => F m j - F 0 j)| ≤
      ((m:ℝ) / n) * (carga p w * C / (n:ℝ)^(p+1))

/-- Se conserva el término de borde entero hasta el último paso. -/
def LeyEulerMalla : Prop :=
  ∀ (p N : ℕ) (m : ℕ → ℕ) (L C : ℝ) (F : ℕ → ℕ → ℕ → ℝ),
    0 ≤ L → 0 ≤ C →
    (∀ n ≥ N, 0 < n → ((m n):ℝ) ≤ L * n ∧ TaylorLocal p n (m n) C (F n)) →
    (∀ j : ℕ, j ≤ p → Arbol 0 (p-j) (fun n => F n (m n) j - F n 0 j)) →
    Arbol 1 p (fun n => (∑ i ∈ range (m n), F n i 1) / (n:ℝ))

end
end ReinasExistencia
