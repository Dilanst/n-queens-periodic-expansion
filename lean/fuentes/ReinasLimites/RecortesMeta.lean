import ReinasLimites.Base
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- El número de grados puede crecer con la máscara. A es la masa excepcional
y L es un mayorante de los coeficientes para K y J fijos. -/
def FilasCortas (D : OrdenMotor) : Prop :=
  ∃ (lam cara fuera : ℝ) (σ : ℕ → ℝ), 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
    ∀ K J : ℕ, 1 ≤ K → Suficiente K J lam cara fuera (σ K) →
      ∃ (C A c d E L : ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d ∧ 0 ≤ E ∧ 0 ≤ L ∧
        ∀ n : ℕ, N ≤ n → 0 < n →
        OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
        ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
          let r := (D J n).ruta i
          1 ≤ r.T ∧ r.T < n ∧
          (∀ t < r.T, ∀ j ∈ r.s t, ∃ (m : ℕ) (a s : ℝ) (e : ℕ → ℝ),
            0 ≤ a ∧ a ≤ L ∧ (n:ℝ)^fuera ≤ s ∧ ((m:ℝ)+1)^102 ≤ s ∧ Recorte m J a s e ∧ fila r t j - 1 = ∑ l ∈ range m, e l) ∧
          PrefijosBuenos r (C * costeLlegada K J n lam cara (σ K) d) ∧
          ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (E * (1 + (n:ℝ)^(2/3:ℝ)))


def LeyRadioFila : Prop :=
  ∀ (J : ℕ) (L : ℝ), 0 ≤ L → ∃ D : ℝ, 1 ≤ D ∧
    ∀ {m : ℕ} {a s : ℝ}, 0 ≤ a → a ≤ L → D^2 ≤ s → ((m:ℝ)+1)^102 ≤ s →
      (2*(m:ℝ))^2 ≤ s ∧ 2*a*(costeMax m J:ℝ)^51 ≤ s ∧
      costeIns a J / s^(J+1) ≤ 1/2 ∧ 2*costeIns a J ≤ D

def LeyFilasCortas : Prop := ∀ D, FilasCortas D → PaquetesDeFila D

end
end ReinasLimites
