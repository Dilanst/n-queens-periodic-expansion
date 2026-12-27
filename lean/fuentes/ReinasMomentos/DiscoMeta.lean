import ReinasNewton
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- La perturbación cúbica sólo se aplica a las casillas. -/
def factorCelda (i : Indice n) : ℝ := Sum.elim (fun _ => 1) (fun _ => 0) i

/-- El cambio logarítmico de potencial pertenece al espacio de líneas. -/
def giroRaiz (y v : Indice n → ℝ) := -resolvente y v

/-- El cambio relativo de masa es ortogonal en el producto de Gram congelado. -/
def giroMasa (y v : Indice n → ℝ) := v - resolvente y v

def masaNueva (y r : Indice n → ℝ) (i : Indice n) := Real.exp (y i) * (1 + r i)

def mantieneLineas (y r : Indice n → ℝ) : Prop :=
  ∀ a ∈ espacioNewton n,
    ∑ i, masas n i * masaNueva y r i * a i = ∑ i, blancoNewton n i * a i

def perfilMovido (y : Indice n → ℝ) (t : ℝ) (u r : Indice n → ℝ) : Prop :=
  u ∈ espacioNewton n ∧ mantieneLineas y r ∧
  ∀ i, masaNueva y r i * (1 - t * factorCelda i * masaNueva y r i)^3 =
    Real.exp (y i + u i)

def pasoLocal (a u r : ℝ) := colaExp u + (1+r)*(1-(1-a*(1+r))^3)

def pasoDisco (y : Indice n → ℝ) (t : ℝ) (v : Indice n → ℝ) (i : Indice n) :=
  pasoLocal (t * factorCelda i * Real.exp (y i)) (giroRaiz y v i) (giroMasa y v i)

/-- Biyectividad algebraica. El parámetro único es v = r − u. -/
def LeyCambioDisco : Prop :=
  ∀ {n : ℕ} {x : Tabla n}, 0 < n → Exacta x →
    let y := levanta x
    (∀ v, giroRaiz y v ∈ espacioNewton n ∧ mantieneLineas y (giroMasa y v) ∧
      SumasCero (fun i => Real.exp (y i) - masaNueva y (giroMasa y v) i)) ∧
    (∀ t u r, perfilMovido y t u r ↔
      ∃! v, pasoDisco y t v = v ∧ giroRaiz y v = u ∧ giroMasa y v = r)

end
end ReinasMomentos
