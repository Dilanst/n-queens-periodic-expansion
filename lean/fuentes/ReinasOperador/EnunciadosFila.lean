import ReinasOperador.EnunciadosInsercionLocal
import ReinasGanancia.EnunciadosPerdidas

namespace ReinasOperador
open Finset ReinasExistencia
noncomputable section

/-- Descomposición por hijos de un prefijo real del tablero. Los hijos sin
terminaciones contribuyen cero. La segunda igualdad requiere únicamente
la positividad de los pesos de muestreo sobre los hijos admitidos. -/
def LeyFilaExacta : Prop :=
  ∀ {n : ℕ} {ι κ : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι)
    (σ : Equiv.Perm (Fin n) → κ) (t : Finset κ) (P : ℝ) (U p : κ → ℝ),
    (∀ x, Legal x → (σ x ∈ t ↔ π x = i)) → (∀ j ∈ t, 0 < p j) →
    masa π i * Real.exp (-P) =
      (∑ j ∈ t, Real.exp (U j-P) * (masa σ j * Real.exp (-U j))) ∧
    masa π i * Real.exp (-P) =
      ∑ j ∈ t, p j * (Real.exp (U j-P) / p j) * (masa σ j * Real.exp (-U j))

/-- Defecto de fila a la escala requerida por Presupuestos. Se debe aportar
la descomposición del defecto antes del logaritmo y las cotas por coste.
La escala local s puede cambiar entre filas. -/
def LeyFilaLocal : Prop :=
  ∀ {n N J : ℕ} (r : Recorrido n) (t : ℕ) (j : r.ι)
    {A s fuera : ℝ} {e : ℕ → ℝ}, 0 < n → 0 ≤ A → 1 ≤ s → (n:ℝ)^fuera ≤ s →
    (2*(N:ℝ))^2 ≤ s → 2*A*(costeMax N J:ℝ)^51 ≤ s →
    costeIns A J / s^(J+1) ≤ 1/2 → Recorte N J A s e →
    fila r t j - 1 = ∑ a ∈ range N, e a →
    0 < fila r t j ∧
      |Real.log (fila r t j)| ≤ (2*costeIns A J) * (n:ℝ)^(-(fuera*((J:ℝ)+1)))

end
end ReinasOperador
