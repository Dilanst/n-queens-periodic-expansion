import ReinasPuente.InvarianteMeta
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

def centra (u : CampoRaiz) : CampoRaiz where
  valor n := u.valor n - u.coef 0 n
  coef j n := if j = 0 then 0 else u.coef j n

/-- La identidad escalar y el resto completo se conservan sin cota en el
término constante. En L se conserva el valor entero por su prefactor n². -/
def LeyCentro : Prop :=
  (∀ (u : CampoRaiz) k n, RestoCampo (centra u) k n = RestoCampo u k n) ∧
  logPredictor Pfis detFis (centra Efis) Lfis (centra bfis) = predictorFis

def RestoFirmadoK : Prop :=
  ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (fun n =>
    -(n:ℝ) * RestoCampo Efis (k+1) n - (n:ℝ)^2 * RestoCampo Lfis (k+2) n + RestoCampo bfis k n)

def LeyKPorResto : Prop :=
  LeyOrigenFilaFisica → RestoFirmadoK → Trayectorias → Mallas (juntaFis Λlazos) → TodosK

def LeyKPorCentro : Prop :=
  LeyOrigenFilaFisica → SumaAcotada (centra Efis) → SumaAcotada Lfis →
  SumaAcotada (centra bfis) → Trayectorias → Mallas (juntaFis Λlazos) → TodosK

def DiferenciaSegunda (x y : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ) * (juntaFis Λlazos 1 n - x) + juntaFis Λlazos 2 n)
    atTop (𝓝 y)

/-- Un solo límite conjunto decide los dos coeficientes constantes. -/
def LeyCoincide : Prop :=
  TodosK → ∀ x y, DiferenciaSegunda x y ↔
    ConcluyeDos predictorFis (x + salto 1) (y + salto 2)
end
end ReinasPuente
