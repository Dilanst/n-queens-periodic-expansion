import ReinasPaso.HistoriaMeta
import ReinasPaso.MascaraMeta
import ReinasPaso.FilasMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

structure Datos (n : ℕ) where
  T : ℕ
  F : OrdenFila n → Freno n
  P : OrdenFila n → ℕ → Posicion n → ℝ
  H : OrdenFila n → Posicion n → Prop
  p : ℝ

variable {n : ℕ}
def bueno (D : Datos n) (σ : OrdenFila n) (a : Historia n) := a.1 = D.T ∧ D.H σ a.2
def residualDe (σ : OrdenFila n) (a : Historia n) := cuentaResidual (filasRuta σ a.1) a.2
def pot (D : Datos n) (σ : OrdenFila n) := valorParado D.p (D.P σ)
def enlaceHijo (D : Datos n) (σ : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  ∑ y ∈ sigueHijos σ t z, Real.exp (pot D σ (t+1,y) - pot D σ (t,z))

def rara (D : Datos n) : ℝ :=
  (∑ σ : OrdenFila n, ∑ a ∈ tramoReal σ (D.F σ) D.T,
    if bueno D σ a then (0:ℝ) else Real.exp (pot D σ a-D.p)) / Fintype.card (OrdenFila n)

/-- Se usa la máscara en el instante real de parada, incluido el prefijo vacío. -/
def Local (D : Datos n) (J : ℕ) (fuera L η δ b : ℝ) : Prop :=
  1 ≤ D.T ∧ D.T < n ∧ ∀ π : OrdenFila n,
    (∀ t < D.T, ∀ z, ParcialLegal π t z → sinSalida π (D.F π) t z → ¬D.F π t z →
      RecorteHasta n J fuera L η (enlaceHijo D π t z)) ∧
    (∀ a ∈ tramoReal π (D.F π) D.T, bueno D π a →
      0 < residualDe π a ∧ |Real.log (residualDe π a) - pot D π a| ≤ δ) ∧
    ∀ a ∈ tramoReal π (D.F π) D.T, ¬bueno D π a →
      residualDe π a * Real.exp (-pot D π a) ≤ Real.exp b

def Fisicas (d : ∀ n, Datos n) (J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (C A c d₀ E L : ℝ) (N : ℕ), ErrorO 4 η ∧
    0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧
    ∀ n ≥ N, 0 < n →
      rara (d n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
      Local (d n) J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ)))

def LeyMotor : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ},
    Fisicas d J lam cara fuera σ →
    ∃ D : OrdenMotor, (∀ n, (D J n).p = (d n).p) ∧ CortasEn D J lam cara fuera σ

end
end ReinasPaso
