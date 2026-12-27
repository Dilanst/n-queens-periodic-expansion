import ReinasEnergia.Origen
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
open scoped Topology
set_option maxHeartbeats 900000

variable {n : ℕ}

/-- Variación en cero. No se imponen condiciones sobre el tamaño de v. -/
structure Variacion (n : ℕ) where
  p : Fin n → Fin n → ℝ
  v : Fin n → Fin n → ℝ
  r : Fin n → ℝ
  c : Fin n → ℝ
  d : Fin (2*n) → ℝ
  a : Fin (2*n) → ℝ
  logp : ∀ i j, Real.log (p i j) = r i + c j + d (idD i j) + a (idA i j)
  filas : ∀ i, ∑ j, v i j = 0
  columnas : ∀ j, ∑ i, v i j = 0

/-- En las líneas oblicuas, el margen diferenciado determina la vacante.
Los extremos sin casillas aportan cero. -/
def oblicua (s : ℝ) (p : Fin n → Fin n → ℝ)
    (D : Fin n → Fin n → Fin (2*n)) (z : Fin (2*n) → ℝ) :=
  mediaLinea s fun k => (s*(∑ i, ∑ j, if D i j = k then p i j else 0)) * z k

def vacanciaPrima (s : ℝ) (u : Variacion n) :=
  -oblicua s u.v idD (fun k => u.d k + 1) - oblicua s u.v idA (fun k => u.a k + 1)

def segundoFisico (s : ℝ) (u : Variacion n) :=
  mediaCelda s fun i j => (u.p i j)^2

def accionPrima (s : ℝ) (u : Variacion n) :=
  mediaCelda s (fun i j => (-Real.log (u.p i j)-4)*u.v i j + 3/2*(u.p i j)^2) -
    vacanciaPrima s u

/-- La derivada p' de la parte lineal de S se cancela contra la vacante
en las oblicuas y tiene margen cero en ambos ejes. Resta 3p² por línea. -/
def diagonalPrima (s : ℝ) (u : Variacion n) :=
  let w := fun i j => 3*(u.p i j)^2
  (mediaCelda s w + mediaCelda s (fun i j => w j i) +
    oblicua s w idD (fun _ => 1) + oblicua s w idA (fun _ => 1))/2

def logLocalDos (s : ℝ) (u : Variacion n) :=
  mediaCelda s fun i j =>
    -(1/2)*((-4*u.v i j - (4*u.p i j)^2/2) - 4*(-u.v i j - (u.p i j)^2/2))

def LeyVariacion : Prop :=
  ∀ {n : ℕ} (s : ℝ) (u : Variacion n),
    accionPrima s u = (3/2)*segundoFisico s u ∧
    diagonalPrima s u = 6*segundoFisico s u ∧
    logLocalDos s u = 3*segundoFisico s u ∧
    -(accionPrima s u - diagonalPrima s u) - logLocalDos s u -
      (3/2)*segundoFisico s u = 0

/-- Enlace a los campos mediante las expresiones antes de simplificar. -/
def DatosArranque (det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L : CampoRaiz) : Prop :=
  ∀ᶠ n in atTop, ∃ u : Variacion n, let s := 1/(n:ℝ);     0 < det n ∧ M₂ n = segundoFisico s u ∧ B 0 n = -(3/2)*M₂ n ∧ T 0 n = 0 ∧
    J.coef 1 n = accionPrima s u - diagonalPrima s u ∧ L.coef 0 n = 0 ∧ L.coef 1 n = 0 ∧
    L.coef 2 n = logLocalDos s u

def LeyArranque : Prop :=
  ∀ {det M₂ B T J L}, DatosArranque det M₂ B T J L → IdentidadesOrigen det M₂ B T J L

end
end ReinasEnergia
