import ReinasEnergia.InterpolarMeta
import ReinasEnergia.StirlingPiMeta
import ReinasEnergia.InversaMeta
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas

def LeyCriterioNodos : Prop :=
  (∃ P, Fisico P) ↔ ∃ U B, AproximantesNodos U B

def LeyCriterioFuerte : Prop :=
  (∃ P, Fisico P) ↔ ∃ (U : ℕ → Perfil) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ, 0 < n →
     NodosPerfil n B (U n) ∧ Margenes n (U n) (B/(n:ℝ)^2)

/-- Todas las entradas de la raíz conservan la misma normalización. -/
def principalExacto := cabezaStirling (Real.log (2*Real.pi)/2)

def LeyCierreReducido : Prop :=
  ∀ (D : OrdenMotor) (P₀ det ℓ : ℕ → ℝ) (a B T : ℕ → ℕ → ℝ),
    (∃ U b, AproximantesNodos U b) → PaquetesDeFila D →
    (∀ J : ℕ, 1 ≤ J → ∃ M : ℕ, ∀ n ≥ M, 0 < n →
      (D J n).p = inicial P₀ det B T J n ∧
      ∀ i < J, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    (∀ J : ℕ, 1 ≤ J → ErrorO (J+1)
      (fun n => principal P₀ det principalExacto B T n - ℓ n - parcial a J n)) →
    (∀ (P : Perfil) (hp : Fisico P), ∀ δ, 0 < δ → δ ≤ 1 →
     DatosL2 P (columnas P) (operador hp) Representa δ →
     ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Rama P p (junta a B j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q ℓ) c

end
end ReinasEnergia
