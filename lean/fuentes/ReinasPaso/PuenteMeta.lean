import ReinasPaso.ParadaMeta
import ReinasPaso.FlujoMeta
import ReinasPaso.PesoMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

def pref (π : OrdenFila n) (a : Historia n) (t : ℕ) : Historia n :=
  (t, restringe π t a.2)

/-- q se evalúa en el hijo, que identifica sin ambigüedad al padre.
La acción A contiene exclusivamente la parte que cambia por fila. -/
def Bethe (D : Datos n) (π : OrdenFila n) (q : ProbFila n) (A : ProbFila n) (B C : ℝ) : Prop :=
  (∀ t < D.T, ∀ z, ParcialLegal π t z → sinSalida π (D.F π) t z → ¬D.F π t z →
    (∑ y ∈ sigueHijos π t z, q t y) = 1 ∧
    ∀ y ∈ sigueHijos π t z, 0 < q t y ∧
      |A (t+1) y - A t z - Real.log (q t y)| ≤ C / (n:ℝ)) ∧
  ∀ a ∈ tramoReal π (D.F π) D.T,
    |(pot D π a - A a.1 a.2) - (D.p - A 0 (restringe π 0 a.2))| ≤ B

def W (D : Datos n) (π : OrdenFila n) (q : ProbFila n) (a : Historia n) :=
  Real.exp (pot D π a - D.p) / probRuta π q a

def Y (D : Datos n) (π : OrdenFila n) (a : Historia n) :=
  residualDe π a * Real.exp (-pot D π a)

def masaMala (D : Datos n) (q : OrdenFila n → ProbFila n) : ℝ :=
  (∑ π : OrdenFila n, ∑ a ∈ tramoReal π (D.F π) D.T,
    if bueno D π a then 0 else probRuta π (q π) a) / Fintype.card (OrdenFila n)

def LeyPorOrden : Prop :=
  ∀ {n : ℕ} {D : Datos n} {π : OrdenFila n} {q A : ProbFila n} {B C : ℝ},
    0 < n → D.T ≤ n → 0 ≤ C → Bethe D π q A B C →
    (∑ a ∈ tramoReal π (D.F π) D.T, probRuta π q a) = 1 ∧
    (∀ a ∈ tramoReal π (D.F π) D.T,
      0 < probRuta π q a ∧ Real.exp (-(B+C)) ≤ W D π q a ∧ W D π q a ≤ Real.exp (B+C)) ∧
    Q n * Real.exp (-D.p) =
      ∑ a ∈ tramoReal π (D.F π) D.T, probRuta π q a * W D π q a * Y D π a

def LeyMala : Prop :=
  ∀ {n : ℕ} {D : Datos n} {q A : OrdenFila n → ProbFila n} {B C : ℝ},
    0 < n → D.T ≤ n → 0 ≤ C → (∀ π, Bethe D π (q π) (A π) B C) →
    rara D ≤ Real.exp (B+C) * masaMala D q

end
end ReinasPaso
