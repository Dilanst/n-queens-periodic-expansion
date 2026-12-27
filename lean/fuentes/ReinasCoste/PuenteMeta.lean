import ReinasComparacion.CorolarioMeta
import ReinasExistencia.Base

/-!
# Enunciados: el puente de cor:second con la forma de error de la parte del predictor

`LeyCoeficientesPredictor` concluye con `ErrorO 3` y `corolario` pide un
límite. Este puente no importa módulos del predictor que dependan de `SoporteL2`; la aplicación a su residuo
y la igualdad `estacionario = estacionarios` van en la compilación conjunta.
-/

namespace ReinasCoste

open Filter Topology ReinasExistencia

/-- cor:second desde R = a/n + b/n² + O(n^{−3}) y n R → 𝔠 (artículo 5). -/
def LeyPuenteCorolario : Prop :=
  ∀ (R : ℕ → ℝ) (a b cerr : ℝ),
    ErrorO 3 (fun n => R n - (a / n + b / (n : ℝ) ^ 2)) →
    Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop (𝓝 cerr) →
    a = cerr ∧ Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (R n - cerr / n)) atTop (𝓝 b) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.exp (R n) - 1 - cerr / n)) atTop (𝓝 (b + cerr ^ 2 / 2))

end ReinasCoste
