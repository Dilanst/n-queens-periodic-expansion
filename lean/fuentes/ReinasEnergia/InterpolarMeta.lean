import ReinasEnergia.LimiteMeta
import ReinasEnergia.Margenes

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

/-- Sólo se inspeccionan los valores del campo en los nodos designados. -/
def CotaNodos {m : ℕ} (B : ℝ) (x : Fin m → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ i, 0 ≤ f (x i) ∧ f (x i) ≤ B) ∧
  ∀ i j, |f (x j) - f (x i)| ≤ B * |x j - x i|

def nd (n : ℕ) (k : Fin (2*n)) : ℝ := (k.val:ℝ)/n - 1
def na (n : ℕ) (k : Fin (2*n)) : ℝ := (k.val:ℝ)/n

def NodosPerfil (n : ℕ) (B : ℝ) (P : Perfil) : Prop :=
  CotaNodos B (@medio n) P.fila ∧ CotaNodos B (@medio n) P.columna ∧
  CotaNodos B (nd n) P.resta ∧ CotaNodos B (na n) P.suma

def IgualesNodos (n : ℕ) (V U : Perfil) : Prop :=
  (∀ i : Fin n, V.fila (medio i) = U.fila (medio i)) ∧
  (∀ i : Fin n, V.columna (medio i) = U.columna (medio i)) ∧
  (∀ k, V.resta (nd n k) = U.resta (nd n k)) ∧
  (∀ k, V.suma (na n k) = U.suma (na n k))

def AproximantesNodos (U : ℕ → Perfil) (B : ℝ) : Prop :=
  (∀ᶠ n in atTop, NodosPerfil n B (U n)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Margenes n (U n) ε

def LeyInterpolar : Prop :=
  ∀ {U B}, AproximantesNodos U B →
    ∃ V, Aproximantes V B ∧ ∀ᶠ n in atTop, IgualesNodos n (V n) (U n)

def LeyRestringir : Prop := ∀ {U B}, Aproximantes U B → AproximantesNodos U B

end
end ReinasEnergia
