import ReinasGanancia.EnunciadosOrden
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ReinasGanancia
open ReinasExistencia ReinasAnaliticas
noncomputable section

/-- Con p = K+1 las tres tasas corresponden a la hoja, la cara de
llegada y la fila exterior, en este orden. La pérdida σ se fija antes de J. -/
def Suficiente (K J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  K ≤ J ∧ 2 ≤ J ∧
  (K:ℝ)+1+σ ≤ lam*((J:ℝ)+1) ∧
  (K:ℝ)+2+σ ≤ cara*((J:ℝ)+1) ∧
  (K:ℝ)+2 ≤ fuera*((J:ℝ)+1)

def LeyEscogeJ : Prop :=
  ∀ (K : ℕ) {lam cara fuera : ℝ} (σ : ℝ),
    0 < lam → 0 < cara → 0 < fuera → ∃ J, Suficiente K J lam cara fuera σ

def LeyDosTercios : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    E * (1 + (n:ℝ)^(2/3:ℝ)) ≤ ε*(n:ℝ)

def LeyBajaPotencia : Prop :=
  ∀ (n k : ℕ) {t : ℝ}, 0 < n → t ≤ -(k:ℝ) → (n:ℝ)^t ≤ 1 / (n:ℝ)^k

def LeyColaPotencia : Prop :=
  ∀ (p : ℕ) (s d : ℝ), 0 < d → ∃ (L : ℝ) (N : ℕ), 0 ≤ L ∧
    ∀ n : ℕ, N ≤ n → 0 < n → (n:ℝ)^s * Real.exp (-d*(n:ℝ)) ≤ L / (n:ℝ)^p

/-- Se usa la escala n, una vez absorbida la comparación de tamaños
m y s con n en las constantes. Se conserva el coste de una fila por
cada paso, la amplificación n^σ, la cola y el contorno con A = K+3. -/
def costeLlegada (K J n : ℕ) (lam cara σ d : ℝ) : ℝ :=
  (n:ℝ)^σ * ((n:ℝ)^(-(lam*((J:ℝ)+1))) + (n:ℝ) * (n:ℝ)^(-(cara*((J:ℝ)+1)))) +
  (n:ℝ)^(2+σ) * Real.exp (-d*(n:ℝ)) +
  (n:ℝ)^2 * (n:ℝ)^(-((K:ℝ)+3))

def LeyCosteLlegada : Prop :=
  ∀ {K J : ℕ} {lam cara fuera σ d : ℝ}, Suficiente K J lam cara fuera σ →
    0 < d → ∃ (L : ℝ) (N : ℕ), 1 ≤ L ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      costeLlegada K J n lam cara σ d ≤ L / (n:ℝ)^(K+1)

/-- Hipótesis locales en la escala de los márgenes. Las tres tasas son
fijas y positivas. Se puede tomar σ K = (K+3) log_R L*. Los coeficientes
y umbrales de las estimaciones pueden depender de los dos órdenes. -/
def Presupuestos (D : OrdenMotor) : Prop :=
  ∃ (lam cara fuera : ℝ) (σ : ℕ → ℝ), 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
    ∀ K J : ℕ, 1 ≤ K → Suficiente K J lam cara fuera (σ K) →
      ∃ (C A c d E : ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d ∧ 0 ≤ E ∧
        ∀ n : ℕ, N ≤ n → 0 < n →
        OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
        ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
          let r := (D J n).ruta i
          1 ≤ r.T ∧ r.T < n ∧
          (∀ t < r.T, ∀ j ∈ r.s t, 0 < fila r t j ∧
            |Real.log (fila r t j)| ≤ C * (n:ℝ)^(-(fuera*((J:ℝ)+1)))) ∧
          PrefijosBuenos r (C * costeLlegada K J n lam cara (σ K) d) ∧
          ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (E * (1 + (n:ℝ)^(2/3:ℝ)))

def LeyRutasPerdidas : Prop :=
  ∀ D : OrdenMotor, Presupuestos D → OrdenRutas D

def LeyTransferenciaPerdidas : Prop :=
  ∀ (D : OrdenMotor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    OrdenRaiz D ℓ u → Presupuestos D → Mallas u →
    Local ℓ u ∧ (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ Transferencia (residuoLog Q ℓ) u

end
end ReinasGanancia
