import ReinasOperador.EnunciadosRestos

namespace ReinasOperador
open Finset
noncomputable section

/-- Los grados a+1 de la expansión tienen dos errores. El primero procede
de la truncación geométrica en g. En la parte retenida, R i a es la
contribución del coste J+1+i al grado a+1. La hipótesis de coste es
una estimación en norma, anterior a toda cancelación entre grados. -/
def Recorte (N J : ℕ) (A s : ℝ) (e : ℕ → ℝ) : Prop :=
  ∃ (F : ℕ → ℝ → ℝ) (c R : ℕ → ℕ → ℝ),
    (∀ a < N, Paquete N ((s/2)^(a+1)) (F a) (c a)) ∧
    (∀ i < costeMax N J-J, (∑ a ∈ range N, |R i a|) ≤ mayorante A s (J+1+i)) ∧
    ∀ a < N, e a = residuo (F a) (c a) (gradoAux N J+1) (1/s) +
      ∑ i ∈ range (costeMax N J-J), R i a

def costeIns (A : ℝ) (J : ℕ) := 1 + 2*A^(J+1)*((J+1).factorial:ℝ)^51

def LeyInsercionLocal : Prop :=
  ∀ {N J : ℕ} {A s : ℝ} {e : ℕ → ℝ},
    0 ≤ A → 1 ≤ s → (2*(N:ℝ))^2 ≤ s → 2*A*(costeMax N J:ℝ)^51 ≤ s →
    Recorte N J A s e → (∑ a ∈ range N, |e a|) ≤ costeIns A J / s^(J+1)

end
end ReinasOperador
