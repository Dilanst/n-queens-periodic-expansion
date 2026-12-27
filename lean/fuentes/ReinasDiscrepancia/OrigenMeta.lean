import ReinasTrayecto

namespace ReinasDiscrepancia
open Filter Finset ReinasEnergia
noncomputable section

/-- Forma de la ley de coste cero para las masas de un tablero. La prueba
de esta ley para la suma de diagramas corresponde a la parte de lazos. -/
def CosteCeroTC {n : ℕ} (x : Fin n → Fin n → ℝ) (b₀ : ℝ) : Prop :=
  ∀ (s : ℝ) (p : Fin n → Fin n → ℝ), (∀ i j, x i j = s * p i j) →
    b₀ = -(3 / 2) * (s * ∑ i, s * ∑ j, (p i j)^2)

def LeyOrigenFisicoTC : Prop :=
  ∀ {n : ℕ} {X : Fin n → Fin n → ℝ} {s b₀ : ℝ} (u : Variacion n),
    CosteCeroTC X b₀ → (∀ i j, X i j = s * u.p i j) →
    b₀ = -(3 / 2) * segundoFisico s u

def LeyOrigenTorresTC : Prop :=
  ∀ {n : ℕ} {Y : Fin n → Fin n → ℝ} {t₀ : ℝ},
    CosteCeroTC Y t₀ → (∀ i j, Y i j = 0) → t₀ = 0

/-- La variación fija las masas físicas y el fondo de torres tiene masas
nulas. En ambos tableros se pide la ley antes de especializar la escala. -/
def InicioTC (det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L : CampoRaiz) : Prop :=
  ∀ᶠ n in atTop, ∃ (u : Variacion n) (X Y : Fin n → Fin n → ℝ),
    let s := 1 / (n : ℝ)
    0 < det n ∧ M₂ n = segundoFisico s u ∧
    (∀ i j, X i j = s * u.p i j) ∧ (∀ i j, Y i j = 0) ∧
    CosteCeroTC X (B 0 n) ∧ CosteCeroTC Y (T 0 n) ∧
    J.coef 1 n = accionPrima s u - diagonalPrima s u ∧ L.coef 0 n = 0 ∧
    L.coef 1 n = 0 ∧ L.coef 2 n = logLocalDos s u

def LeyOrigenTC : Prop :=
  ∀ {det M₂ B T J L}, InicioTC det M₂ B T J L → DatosArranque det M₂ B T J L

end
end ReinasDiscrepancia
