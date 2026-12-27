import ReinasPaso.Base
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- El resto después del recorte es uniforme en órdenes, tiempos y prefijos.
Tanto la escala s como el número de grados m se permiten locales. -/
def RecorteHasta (n J : ℕ) (fuera L η x : ℝ) : Prop :=
  ∃ (m : ℕ) (a s : ℝ) (e : ℕ → ℝ),
    0 ≤ a ∧ a ≤ L ∧ (n:ℝ)^fuera ≤ s ∧ ((m:ℝ)+1)^102 ≤ s ∧
    Recorte m J a s e ∧ |x - 1 - ∑ l ∈ range m, e l| ≤ |η|

/-- Se fija una única sección (2,J) de las hipótesis de filas. La sucesión η
acota sólo la parte del defecto de fila no cubierta por los paquetes. -/
def CortasEn (D : OrdenMotor) (J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (C A c d E L : ℝ) (N : ℕ), ErrorO 4 η ∧
    0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d ∧ 0 ≤ E ∧ 0 ≤ L ∧
    ∀ n ≥ N, 0 < n →
      OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
      ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
        let r := (D J n).ruta i
        1 ≤ r.T ∧ r.T < n ∧
        (∀ t < r.T, ∀ j ∈ r.s t, RecorteHasta n J fuera L (η n) (fila r t j)) ∧
        PrefijosBuenos r (C * costeLlegada 2 J n lam cara σ d) ∧
        ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (E * (1 + (n:ℝ)^(2/3:ℝ)))

def LeyRestoExponencial : Prop :=
  ∀ (A b c : ℝ), 0 < c → ErrorO 4 (fun n => A * ((n:ℝ)^b * Real.exp (-c*(n:ℝ))))

def LeyCortasPrevias : Prop :=
  ∀ {D : OrdenMotor}, FilasCortas D →
    ∃ lam cara fuera σ : ℝ, 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
      ∀ J, Suficiente 2 J lam cara fuera σ → CortasEn D J lam cara fuera σ

def LeyRecorteCuatro : Prop :=
  ∀ {J : ℕ} {lam cara fuera σ L : ℝ} {η : ℕ → ℝ},
    Suficiente 2 J lam cara fuera σ → 0 ≤ L → ErrorO 4 η →
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ n ≥ N, 0 < n →
      ∀ x : ℝ, RecorteHasta n J fuera L (η n) x →
        0 < x ∧ |Real.log x| ≤ B / (n:ℝ)^4

def LeyViaDeCortas : Prop :=
  ∀ {D : OrdenMotor} {J : ℕ} {lam cara fuera σ : ℝ},
    Suficiente 2 J lam cara fuera σ → CortasEn D J lam cara fuera σ → ViaDos D J

end
end ReinasPaso
