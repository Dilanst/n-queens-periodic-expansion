import ReinasEquilibrio.Final
import ReinasEquilibrio.Unica
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

open Filter ReinasOperador ReinasL2

/-- Los mismos cuatro conjuntos de nodos intervienen en el equilibrio,
el control del tamaño, la variación y el paso a un perfil físico. -/
def Ajuste (n : ℕ) (V P : Perfil) (ε : ℝ) : Prop :=
  (∀ i : Fin n, |V.fila (medio i) - P.fila (medio i)| ≤ ε) ∧
  (∀ j : Fin n, |V.columna (medio j) - P.columna (medio j)| ≤ ε) ∧
  (∀ k, |V.resta (nd n k) - P.resta (nd n k)| ≤ ε) ∧
  (∀ k, |V.suma (na n k) - P.suma (na n k)| ≤ ε)

def LeyCertificado : Prop :=
  ∃ (X : ∀ n : ℕ, Tabla n) (B : ℝ) (P : Perfil) (hp : Fisico P),
    0 < B ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, P.fila t = P.columna t) ∧
    (∀ n : ℕ, 128 ≤ n →
      Exacta (X n) ∧ (X n).r = (X n).c ∧
      (∀ y : Tabla n, Exacta y → y.r = y.c → y = X n) ∧
      NodosPerfil n B (tablaPerfil (X n)) ∧
      Margenes n (tablaPerfil (X n)) 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, 128 ≤ n ∧ N ≤ n ∧
      Ajuste n (tablaPerfil (X n)) P ε) ∧
    (∃ δ, 0 < δ ∧ δ ≤ 1 ∧ DatosL2 P (columnas P) (operador hp) Representa δ) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → Margenes n P (A/(n:ℝ)^2)

end
end ReinasEquilibrio
