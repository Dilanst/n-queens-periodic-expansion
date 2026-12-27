import ReinasExistencia.EnunciadosRuta

namespace ReinasExistencia
open ReinasAnaliticas

/-- La periodicidad se enuncia en ℤ.
Se normaliza a cero el índice sin usar para expresar unicidad literal. -/
def PeriodoZ (f : ℤ → ℝ) (p : ℕ) : Prop := ∀ z : ℤ, f (z+p) = f z

def SerieZ (R : ℕ → ℝ) (c : ℕ → ℤ → ℝ) : Prop :=
  c 0 = (fun _ => 0) ∧ (∀ j : ℕ, 1 ≤ j → ∃ p : ℕ, 0 < p ∧ PeriodoZ (c j) p) ∧
  Desarrollo R (fun j n => c j n)

def LeyExtensionZ : Prop :=
  ∀ f : ℕ → ℝ, Ciclica f → ∃ g : ℤ → ℝ,
    (∃ p : ℕ, 0 < p ∧ PeriodoZ g p) ∧ ∀ n : ℕ, g n = f n

def LeyIdentidadZ : Prop :=
  ∀ (f g : ℤ → ℝ) (p q : ℕ), 0 < p → 0 < q → PeriodoZ f p → PeriodoZ g q →
    (∀ n : ℕ, f n = g n) → f = g

def LeySerieZ : Prop :=
  ∀ (R : ℕ → ℝ) (a : ℕ → ℕ → ℝ), Desarrollo R a → ∃! c, SerieZ R c

def LeyPeriodica : Prop :=
  ∀ (M : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Raiz M ℓ u → Rutas M → Eliminable u →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q ℓ) c

end ReinasExistencia
