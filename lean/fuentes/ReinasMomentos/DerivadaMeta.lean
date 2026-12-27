import ReinasMomentos.HolomorfaMeta
import ReinasMomentos.Cuadrado

namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Respuesta del vector auxiliar, antes de proyectar sobre el espacio de líneas. -/
def tangenteAux (y : Indice n → ℝ) (i : Indice n) : ℝ :=
  3 * factorCelda i * Real.exp (y i)

/-- En el origen se anula la parte lineal de la cola exponencial y también
la variación del segundo argumento del cúbico. -/
def LeyDerivadaPaso : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (y : Indice n → ℝ) (v : ℂ → Indice n → ℂ), v 0 = 0 →
    (∀ i, DifferentiableAt ℂ (fun t => v t i) 0) →
    ∀ i, HasDerivAt (fun t => pasoC y t (v t) i) (tangenteAux y i : ℂ) 0

/-- El signo de la respuesta del potencial es el opuesto del de la
proyección del vector auxiliar. La carga original es −3p² en las
casillas y cero en las vacantes. -/
def LeyDerivadaPotencial : Prop :=
  ∀ (X : ∀ n, Tabla n) {n : ℕ}, 0 < n → Exacta (X n) →
    ∀ v : ℂ → Indice n → ℂ, v 0 = 0 →
      (∀ i, AnalyticOnNhd ℂ (fun t => v t i) discoP) →
      (∀ t, ‖t‖ ≤ radioT bajo alto → CampoC (levanta (X n)) t (v t)) →
      ∀ i, HasDerivAt (fun t => potencialC (levanta (X n)) (v t) i)
        (respuestaDos X n i : ℂ) 0

/-- Vínculo con el momento sin elegir coordenadas para el potencial. -/
def LeyDerivadaLectura : Prop :=
  ∀ (X : ∀ n, Tabla n) (Y : Caminos) {n : ℕ}, 0 < n → Exacta (X n) →
    ∀ v : ℂ → Indice n → ℂ, v 0 = 0 →
      (∀ i, AnalyticOnNhd ℂ (fun t => v t i) discoP) →
      (∀ t, ‖t‖ ≤ radioT bajo alto → CampoC (levanta (X n)) t (v t)) →
      lecturaReal casillasDobles 2 parDoble pesoDoble miraDoble Y X n =
        (-2/3:ℝ) * parFisico (fuente (inicial Y n))
          (fun i => (deriv (fun t => potencialC (levanta (X n)) (v t) i) 0).re)

end
end ReinasMomentos
