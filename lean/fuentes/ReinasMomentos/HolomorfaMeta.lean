import ReinasMomentos.DiscoCampos
import ReinasMomentos.DiscoLineal
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Disco abierto de radio independiente de n en el parámetro de la raíz.
La parte cuantitativa se mantiene hasta el círculo exterior incluido. -/
def discoP := Metric.ball (0:ℂ) (radioT bajo alto)

def LeyAnaliticaP : Prop :=
  0 < radioT bajo alto ∧
  ∀ {n : ℕ} {x : Tabla n}, 0 < n → Exacta x →
    let y := levanta x
    ∃ v : ℂ → Indice n → ℂ,
      (∀ t, ‖t‖ ≤ radioT bajo alto →
        bolaC (radioC bajo alto) (v t) ∧ CampoC y t (v t) ∧
        ∀ i, ‖potencialC y (v t) i - (y i : ℂ)‖ ≤ 1/2 ∧
          bajo/2 ≤ ‖masaC y (v t) i‖ ∧ ‖masaC y (v t) i‖ ≤ 2 * alto) ∧
      (∀ i, AnalyticOnNhd ℂ (fun t => v t i) discoP ∧
        AnalyticOnNhd ℂ (fun t => potencialC y (v t) i) discoP ∧
        AnalyticOnNhd ℂ (fun t => masaC y (v t) i) discoP) ∧
      v 0 = 0

end
end ReinasMomentos
