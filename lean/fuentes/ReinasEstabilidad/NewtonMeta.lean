import ReinasEstabilidad.FisicaMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

abbrev Indice (n : ℕ) := (Fin n × Fin n) ⊕ (Fin (2*n) ⊕ Fin (2*n))
def levanta (t : Tabla n) : Indice n → ℝ :=
  Sum.elim (fun ij => z t ij.1 ij.2) (Sum.elim t.d t.a)
def masas (n : ℕ) : Indice n → ℝ :=
  Sum.elim (fun _ => (1 : ℝ)) (fun _ => (n:ℝ))

variable {ι : Type} [Fintype ι]

def RaizProy (V : Submodule ℝ (ι → ℝ)) (w b x : ι → ℝ) : Prop :=
  x ∈ V ∧ ∀ t ∈ V, ∑ i, w i * Real.exp (x i) * t i = ∑ i, b i * t i

def PasoNewton (V : Submodule ℝ (ι → ℝ)) (w b y s : ι → ℝ) : Prop :=
  s ∈ V ∧ ∀ t ∈ V, ∑ i, w i * (Real.exp (y i) + Real.exp (y i) * (s i - y i)) * t i =
    ∑ i, b i * t i

def LeyLevanta : Prop :=
  ∀ (n : ℕ), 0 < n → (∀ i, 1 ≤ masas n i) ∧ (∑ i, masas n i) ≤ 5*(n:ℝ)^2 ∧
    ∃ (V : Submodule ℝ (Indice n → ℝ)) (b : Indice n → ℝ),
      (∀ u, u ∈ V ↔ ∃ x : Tabla n, levanta x = u) ∧
      ∀ x : Tabla n, Exacta x → RaizProy V (masas n) b (levanta x)

def LeyProyeccion : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (w b y : ι → ℝ),
    (∀ i, 1 ≤ w i) → ∃! s, PasoNewton V w b y s

def LeyNewton : Prop :=
  ∀ {L U : ℝ}, 0 < L → 0 < U → ∃ C : ℝ, 0 < C ∧
  ∀ {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {w b x y s : ι → ℝ} {n : ℕ} {ε : ℝ},
    0 < n → (∀ i, 1 ≤ w i) → (∑ i, w i) ≤ 5*(n:ℝ)^2 →
    RaizProy V w b x → (∀ i, Real.exp (x i) ∈ Set.Icc L U) →
    0 ≤ ε → ε ≤ 1 → (∀ i, |y i - x i| ≤ ε) → PasoNewton V w b y s →
    ∀ i, |s i - x i| ≤ C*(n:ℝ)*ε^2

end
end ReinasEstabilidad
