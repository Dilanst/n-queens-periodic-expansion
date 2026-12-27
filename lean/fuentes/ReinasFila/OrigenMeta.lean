import ReinasDiscrepancia
namespace ReinasFila
open Filter Finset ReinasEnergia ReinasDiscrepancia
noncomputable section

variable {α : Type} {lado : α → ℕ}

/-- El tipo de tableros, su tamaño y sus masas son parámetros. Al tomar
los tres de ReinasCoste y F := ReinasCoste.B, el cuerpo es el de
ReinasCoste.LeyB0PredictorFinal, por reducción de definiciones. -/
def CosteUniversalFila (lado : α → ℕ) (x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ)
    (F : ℕ → α → ℝ) : Prop :=
  ∀ (U : α) (s : ℝ) (p : Fin (lado U) → Fin (lado U) → ℝ),
    (∀ i j, x U i j = s * p i j) →
      F 0 U = -(3 / 2) * (s * ∑ i, s * ∑ j, (p i j) ^ 2)

/-- Transporte en ambos índices. Las igualdades de tamaño se necesitan
solamente para n suficientemente grande. -/
def masaFila (x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ)
    (U : α) {n : ℕ} (h : lado U = n) : Fin n → Fin n → ℝ :=
  fun i j => x U (Fin.cast h.symm i) (Fin.cast h.symm j)

/-- La parte física del arranque es independiente del funcional de grafos.
T es el tablero del perfil y T₀ el fondo de torres. -/
def OrigenFisicoFila (lado : α → ℕ) (x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ)
    (T T₀ : ℕ → α) (det M₂ : ℕ → ℝ) (J L : CampoRaiz) : Prop :=
  ∀ᶠ n in atTop, ∃ (u : Variacion n) (e : lado (T n) = n) (e₀ : lado (T₀ n) = n),
    let s := 1 / (n : ℝ)
    0 < det n ∧ M₂ n = segundoFisico s u ∧
    (∀ i j, masaFila (lado := lado) x (T n) e i j = s * u.p i j) ∧
    (∀ i j, masaFila (lado := lado) x (T₀ n) e₀ i j = 0) ∧
    J.coef 1 n = accionPrima s u - diagonalPrima s u ∧ L.coef 0 n = 0 ∧
    L.coef 1 n = 0 ∧ L.coef 2 n = logLocalDos s u

def LeyTrasladoFila : Prop :=
  ∀ {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ}, CosteUniversalFila lado x F →
    ∀ (U : α) {n : ℕ} (h : lado U = n),
      CosteCeroTC (masaFila (lado := lado) x U h) (F 0 U)

def LeyOrigenFila : Prop :=
  ∀ {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α} {det M₂ : ℕ → ℝ} {J L : CampoRaiz},
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ J L →
    InicioTC det M₂ (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J L

def LeyArranqueFila : Prop :=
  ∀ {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α} {det M₂ : ℕ → ℝ} {J L : CampoRaiz},
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ J L →
    DatosArranque det M₂ (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J L

end
end ReinasFila
