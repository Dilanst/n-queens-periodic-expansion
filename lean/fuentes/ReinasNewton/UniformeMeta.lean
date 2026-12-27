import ReinasNewton.Cambio

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor
noncomputable section

def LeyRadioUniforme : Prop :=
  ∀ {C A : ℝ} {n : ℕ}, 0 < C → 0 < A → C*A ≤ (n:ℝ) → ∀ k : ℕ,
    radioFirme C A n k ≤ A / (n:ℝ)^((2^k : ℕ)+1)

/-- Se reserva una potencia de n para mantener una misma constante de error
durante toda la trayectoria. -/
def LeyUniforme : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ (A : ℝ) (N : ℕ), 0 < A ∧ 128 ≤ N ∧
      ∀ n ≥ N, ∀ Y, Trayecto F n Y → ∀ x : Tabla n, Exacta x → x.r = x.c →
        ∀ (k : ℕ) i, |Y k i - levanta x i| ≤ A/(n:ℝ)^((2^k : ℕ)+1) ∧
           |Y k i - levanta x i| ≤ 1/2

def LeySaltoUniforme : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ 128 ≤ N ∧ ∀ n ≥ N, ∀ (k : ℕ) i,
      Real.exp (Y n (k+1) i) - Real.exp (Y n k i) -
        Real.exp (Y n k i)*(Y n (k+1) i-Y n k i) ∈
          Set.Icc (0:ℝ) (B/(n:ℝ)^(2*((2^k : ℕ)+1)))

end
end ReinasNewton
