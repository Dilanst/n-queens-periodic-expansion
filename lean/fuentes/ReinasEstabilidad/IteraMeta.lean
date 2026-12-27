import ReinasEstabilidad.NewtonMeta

namespace ReinasEstabilidad
noncomputable section
variable {ι : Type} [Fintype ι]

def Itera (V : Submodule ℝ (ι → ℝ)) (w b : ι → ℝ) (Y : ℕ → ι → ℝ) : Prop :=
  ∀ k, PasoNewton V w b (Y k) (Y (k+1))

def LeyIniciaItera : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (w b y : ι → ℝ),
    (∀ i, 1 ≤ w i) → ∃ Y : ℕ → ι → ℝ, Y 0 = y ∧ Itera V w b Y

def coefItera (C A : ℝ) : ℕ → ℝ
  | 0 => A
  | k+1 => C * (coefItera C A k)^2

/-- La estimación vale para cualquier sucesión de Newton con este control
inicial, incluso si su punto de partida está fuera del subespacio. -/
def PrecisaItera (L U A E : ℝ) (k N : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {w b x : ι → ℝ}
    {n : ℕ} {Y : ℕ → ι → ℝ},
    N ≤ n → (∀ i, 1 ≤ w i) → (∑ i, w i) ≤ 5*(n:ℝ)^2 →
    RaizProy V w b x → (∀ i, Real.exp (x i) ∈ Set.Icc L U) →
    Itera V w b Y → (∀ i, |Y 0 i - x i| ≤ A/(n:ℝ)^2) →
    ∀ i, |Y k i - x i| ≤ E/(n:ℝ)^(k+2) ∧ |Y k i - x i| ≤ 1

/-- La constante C del paso depende solo de L y U. El umbral de cada
orden sirve para todas las dimensiones, subespacios, raíces y pesos. -/
def LeyIteraExplicita : Prop :=
  ∀ {L U : ℝ}, 0 < L → 0 < U → ∃ C : ℝ, 0 < C ∧
    ∀ {A : ℝ}, 0 < A → ∀ k : ℕ, 0 < coefItera C A k ∧
      ∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, coefItera C A k/(n:ℝ)^(k+2) ≤ 1) ∧
        PrecisaItera L U A (coefItera C A k) k N

def LeyItera : Prop :=
  ∀ {L U A : ℝ}, 0 < L → 0 < U → 0 < A → ∀ k : ℕ,
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, 1 ≤ N ∧ PrecisaItera L U A E k N

end
end ReinasEstabilidad
