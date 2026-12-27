import ReinasExistencia.EnunciadosCompatibilidad

namespace ReinasExistencia

/-- La diferencia con t es de orden o(1/n). -/
def Plano (u : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → |(n:ℝ) * (u n - t)| ≤ ε

/-- Consecuencias de la tasa suave para una fila con corte de grado uno. -/
def Inicio : Prop :=
  ∀ {u : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {t : ℝ}, Corte u a 1 → Plano u t →
    (∀ n, a 0 n = t) ∧ (∀ n, a 1 n = 0) ∧ ErrorO 2 (fun n => u n - t)

end ReinasExistencia
