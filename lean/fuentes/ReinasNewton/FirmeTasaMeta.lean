import ReinasNewton.Firme

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor
noncomputable section

def radioFirme (C A : ℝ) (n k : ℕ) := coefItera C A k / (n:ℝ)^(2^(k+1):ℕ)

/-- Se usa el mismo umbral para todos los pasos. El radio inicial es A/n²
y los siguientes se obtienen multiplicando su cuadrado por C. -/
def LeyTasaFirme : Prop :=
  ∀ {L U : ℝ}, 0 < L → 0 < U → ∃ C : ℝ, 0 < C ∧
    ∀ {A : ℝ}, 0 < A → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ,
      radioFirme C A n k ≤ 1/2 ∧
      ∀ {b x : Indice n → ℝ} {Y : ℕ → Indice n → ℝ},
        RaizProy (espacioNewton n) (masas n) b x →
        (∀ i, Real.exp (x i) ∈ Set.Icc L U) →
        Itera (espacioNewton n) (masas n) b Y →
        (∀ i, |Y 0 i - x i| ≤ A / (n:ℝ)^2) →
        ∀ i, |Y k i - x i| ≤ radioFirme C A n k

def LeyFuerte : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F → ∃ N : ℕ, 128 ≤ N ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ N, ∀ Y, Trayecto F n Y →
      ∀ x : Tabla n, Exacta x → x.r = x.c →
        ∀ i, |Y k i - levanta x i| ≤ C / (n:ℝ)^(2^(k+1):ℕ) ∧
          |Y k i - levanta x i| ≤ 1/2

end
end ReinasNewton
