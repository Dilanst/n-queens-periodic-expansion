import ReinasPuente.Reduccion
import ReinasPuente.Campo
import ReinasPuente.Torres
import ReinasPuente.Lineas
import ReinasEstabilidad.Periodos
import ReinasPaso.Parada
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Cambio simultáneo de los dos fondos. Conserva el coste cero. -/
def salto (j : ℕ) : ℝ := coefStirling j - torresB j 1
def normal (j : ℕ) (T : ReinasCoste.Tablero) :=
  ReinasCoste.B j T + if j = 0 then 0 else salto j / (T.n:ℝ)^j
def fisN (j n : ℕ) := normal j (Tfis Λlazos n)
def fondoN (j n : ℕ) := normal j (torresLazos n)
def filaN := junta (estacionarios Efis Lfis bfis) fisN

def LeyInvariante : Prop :=
  ∀ J n : ℕ, inicial Pfis detFis fisN fondoN J n =
    inicial Pfis detFis sumaFis torresB J n

def LeyNormalizacion : Prop :=
  ∀ j n : ℕ, 0 < j → 0 < n →
    fondoN j n = coefStirling j / (n:ℝ)^j ∧
    filaN j n = juntaFis Λlazos j n + salto j

/-- Versión para existencia. No se presupone la igualdad de ninguna
suma de diagramas de torres con una constante de Stirling. -/
def LeyExistenciaFisica : Prop :=
  LeyTasasFisicas → LeySalidaFis Λlazos → LeyTablasRaiz →
  LeyOrigenFilaFisica → LeyRestosFisicos → LeyFilasEstacionarias → ObjetivoFinal

/-- La elección de fracción, radio y granularidad puede depender del corte J. -/
def motorReal (a ρ : ℕ → ℝ) (m : ℕ → ℕ) : OrdenMotor :=
  fun J n => ReinasPaso.motor (fun k => ReinasTrayecto.para
    (procesoFisico Λlazos (m J) J k) (a J) (ρ J)) J n

def Trayectorias : Prop :=
  ∃ (a ρ : ℕ → ℝ) (m : ℕ → ℕ), OrdenRutas (motorReal a ρ m)

def TodosK : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
  Transferencia (residuoLog Q predictorFis) filaN ∧
  TrianguloZ (residuoLog Q predictorFis) filaN

def LeyTodosK : Prop :=
  LeyOrigenFilaFisica → SumaAcotada Efis → SumaAcotada Lfis → SumaAcotada bfis →
  Trayectorias → Mallas (juntaFis Λlazos) → TodosK
end
end ReinasPuente
