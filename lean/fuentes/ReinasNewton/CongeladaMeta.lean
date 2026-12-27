import ReinasNewton.Firme

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor
noncomputable section
variable {n : ℕ}

def resolvente (y b : Indice n → ℝ) : Indice n → ℝ :=
  if hn : 0 < n then
    Classical.choose (existeFirme (w := fun i => Real.exp (y i))
      (b := fun i => Real.exp (y i) * b i) hn (fun _ => Real.exp_pos _)).exists
  else 0

def colaExp (a : ℝ) := Real.exp a - 1 - a

def LeyDiferenciaResolvente : Prop :=
  ∀ {n : ℕ} {y b c : Indice n → ℝ} {L U R : ℝ},
    0 < n → 0 < L → 0 < U → 0 ≤ R →
    (∀ i, Real.exp (y i) ∈ Set.Icc L U) → (∀ i, |b i - c i| ≤ R) →
    ∀ i, |resolvente y b i - resolvente y c i| ≤ 8*tasa L U*(U*R)

def LeyIdentidadCongelada : Prop :=
  ∀ {n : ℕ} {F : Perfil} {Y : ℕ → Indice n → ℝ} {x : Tabla n},
    0 < n → Trayecto F n Y → Exacta x → ∀ i,
      levanta x i - Y 0 i = (Y 1 i - Y 0 i) -
        resolvente (Y 0) (fun j => colaExp (levanta x j - Y 0 j)) i

end
end ReinasNewton
