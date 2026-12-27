import ReinasMomentos.HolomorfaMeta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Lectura real en t = 1/n y coeficientes reales de la serie de Cauchy.
La definición no requiere una elección de coeficientes fuera del disco. -/
def campoCauchy (R : ℝ) (f : ℕ → ℂ → ℂ) : CampoRaiz where
  valor n := (f n ((1/(n:ℝ) : ℝ) : ℂ)).re
  coef j n := ((cauchyPowerSeries (f n) 0 R).coeff j).re

def LeyRadioCauchy : Prop :=
  ∀ {R M : ℝ} {N : ℕ} {f : ℕ → ℂ → ℂ}, 0 < R → 0 ≤ M →
    (∀ n ≥ N, 0 < n → DifferentiableOn ℂ (f n) (Metric.closedBall 0 R) ∧
      ∀ t : ℂ, ‖t‖ = R → ‖f n t‖ ≤ M) →
    (∀ n ≥ N, 0 < n → ∀ j, |(campoCauchy R f).coef j n| ≤ M * (R⁻¹)^j) ∧
      RadioUniforme (campoCauchy R f)

/-- Toda elección de casilla o vacante a cada tamaño tiene el mismo radio.
Los potenciales se centran en el equilibrio antes de aplicar Cauchy. -/
def LeyRadioCoordenadas : Prop :=
  ∀ {X : ∀ n, Tabla n}, (∀ n ≥ 128, Exacta (X n)) →
  ∃ V : ∀ n, ℂ → Indice n → ℂ,
    (∀ n ≥ 128, ∀ t, ‖t‖ ≤ radioT bajo alto → CampoC (levanta (X n)) t (V n t)) ∧
    ∀ (i : ∀ n, 128 ≤ n → Indice n),
    let p := fun n t => if h : 128 ≤ n then masaC (levanta (X n)) (V n t) (i n h) else 0
    let u := fun n t => if h : 128 ≤ n then
      potencialC (levanta (X n)) (V n t) (i n h) - (levanta (X n) (i n h) : ℂ) else 0
    RadioUniforme (campoCauchy (radioT bajo alto / 2) p) ∧
    RadioUniforme (campoCauchy (radioT bajo alto / 2) u)

end
end ReinasMomentos
