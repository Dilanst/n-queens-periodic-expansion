import ReinasNewton.Lineas

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio Finset
noncomputable section
variable {n : ℕ}

/-- Las masas geométricas multiplican ambos miembros. El dato b se acota
antes de multiplicarlo por n en las vacantes. -/
def GramFirme (w b u : Indice n → ℝ) : Prop :=
  u ∈ espacioNewton n ∧ ∀ t ∈ espacioNewton n,
    (∑ i, masas n i * w i * u i * t i) = ∑ i, masas n i * b i * t i

def LeyExisteFirme : Prop :=
  ∀ {n : ℕ} {w b : Indice n → ℝ}, 0 < n → (∀ i, 0 < w i) → ∃! u, GramFirme w b u

/-- Cota uniforme en la dimensión y sin hipótesis de simetría. -/
def LeyFirme : Prop :=
  ∀ {n : ℕ} {L U R : ℝ} {w b u : Indice n → ℝ}, 0 < n → 0 < L → 0 < U → 0 ≤ R →
    (∀ i, w i ∈ Set.Icc L U) → (∀ i, |b i| ≤ R) → GramFirme w b u →
    ∀ i, |u i| ≤ 8 * tasa L U * R

def LeyNewtonFirme : Prop :=
  ∀ {L U : ℝ}, 0 < L → 0 < U → ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {b x y s : Indice n → ℝ} {ε : ℝ}, 0 < n →
      RaizProy (espacioNewton n) (masas n) b x →
      (∀ i, Real.exp (x i) ∈ Set.Icc L U) →
      0 ≤ ε → ε ≤ 1 → (∀ i, |y i - x i| ≤ ε) →
      PasoNewton (espacioNewton n) (masas n) b y s →
      ∀ i, |s i - x i| ≤ C*ε^2

end
end ReinasNewton
