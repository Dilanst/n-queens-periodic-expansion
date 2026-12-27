import ReinasPaso.HistoriaMeta

namespace ReinasPaso
open ReinasEstabilidad Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

abbrev ProbFila (n : ℕ) := ℕ → Posicion n → ℝ

def camino (π : OrdenFila n) (q : ProbFila n) (a : Historia n) (t : ℕ) :=
  q t (restringe π (t+1) a.2)

def probRuta (π : OrdenFila n) (q : ProbFila n) (a : Historia n) :=
  ∏ t ∈ range a.1, camino π q a t

/-- Sólo las filas aún activas deben repartir su masa entre los hijos. -/
def LeyFlujoParado : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (F : Freno n) (T : ℕ) (q : ProbFila n),
    (∀ t < T, ∀ z : Posicion n, ParcialLegal π t z → sinSalida π F t z → ¬ F t z →
      (∑ y ∈ sigueHijos π t z, q t y) = 1) →
    (∑ a ∈ tramoReal π F T, probRuta π q a) = 1

end
end ReinasPaso
