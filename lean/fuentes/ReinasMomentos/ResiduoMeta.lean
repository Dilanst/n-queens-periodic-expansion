import ReinasMomentos.Derivada
import ReinasMomentos.RadioFisico
import ReinasMomentos.Mixta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

open ReinasOperador ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas

def margenCauchy := radioT bajo alto / 2
def errorCampo (C : ℝ) := (amplificaC bajo alto * (2*C) + C)

/-- Para transportar la derivada no hace falta construir una solución del
problema aproximado. Es suficiente un vector de prueba en cada punto del círculo.
No se presupone que la elección del vector sea continua ni holomorfa. -/
def PruebaEnCirculo (X : ∀ n, Tabla n) (g : ∀ n, ℂ → Indice n → ℂ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
    (∀ i, DifferentiableOn ℂ (fun t => g n t i) (Metric.closedBall 0 margenCauchy)) ∧
    ∀ t : ℂ, ‖t‖ = margenCauchy → ∃ w,
      bolaC (radioC bajo alto) w ∧
      (∀ i, ‖w i - pasoC (levanta (X n)) t w i‖ ≤ C/(n:ℝ)^2) ∧
      (∀ i, ‖potencialC (levanta (X n)) w i - g n t i‖ ≤ C/(n:ℝ)^2)

def primeraPrueba (g : ∀ n, ℂ → Indice n → ℂ) (n : ℕ) (i : Indice n) :=
  (deriv (fun t => g n t i) 0).re

def LeyErrorDisco : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {t : ℂ} {ε : ℝ} {v w : Indice n → ℂ},
    0 < n → Exacta x → ‖t‖ ≤ radioT bajo alto → 0 ≤ ε →
    bolaC (radioC bajo alto) v → CampoC (levanta x) t v →
    bolaC (radioC bajo alto) w →
    (∀ i, ‖w i - pasoC (levanta x) t w i‖ ≤ ε) →
    ∀ i, ‖v i - w i‖ ≤ 2*ε ∧
      ‖potencialC (levanta x) v i - potencialC (levanta x) w i‖ ≤
        amplificaC bajo alto * (2*ε) ∧
      ‖masaC (levanta x) v i - masaC (levanta x) w i‖ ≤
        alto * (amplificaC bajo alto * (2*ε))

def LeyComparacionCirculo : Prop :=
  ∀ {X : ∀ n, Tabla n} {g : ∀ n, ℂ → Indice n → ℂ},
  (∀ n ≥ 128, Exacta (X n)) → PruebaEnCirculo X g →
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
      ∀ i, |respuestaDos X n i - primeraPrueba g n i| ≤ C/(n:ℝ)^2

def LeyMomentoEnCirculo : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos} {g : ∀ n, ℂ → Indice n → ℂ},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    PruebaEnCirculo X g →
    ErrorO 2 (fun n => observaDos Y (respuestaDos X) n - observaDos Y (primeraPrueba g) n) ∧
    ∀ {a b}, Corte (masaInicialDos Y) a 3 → Corte (observaDos Y (primeraPrueba g)) b 1 →
      Corte (masaFisicaDos X) (dosTerminos a b) 3

end
end ReinasMomentos
