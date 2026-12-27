import ReinasMomentos.DiscoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Extensión por componentes de la proyección real. -/
def proyC (y : Indice n → ℝ) (z : Indice n → ℂ) (i : Indice n) : ℂ :=
  ⟨resolvente y (fun j => (z j).re) i, resolvente y (fun j => (z j).im) i⟩

def colaC (u : ℂ) := Complex.exp u - 1 - u

def cuboC (a x : ℂ) := x * (1-(1-a*x)^3)

def pasoC (y : Indice n → ℝ) (t : ℂ) (v : Indice n → ℂ) (i : Indice n) :=
  colaC (-proyC y v i) +
    cuboC (t * (factorCelda i : ℂ) * (Real.exp (y i) : ℂ)) (1+(v i - proyC y v i))

def bolaC (R : ℝ) (v : Indice n → ℂ) : Prop := ∀ i, ‖v i‖ ≤ R

def amplificaC (L U : ℝ) := 1 + 2 * (8 * tasa L U * U)

def radioC (L U : ℝ) := (1 / (100 * amplificaC L U)) / amplificaC L U

def radioT (L U : ℝ) := radioC L U / (100 * U)

/-- Contracción uniforme en parámetros complejos. No declara analiticidad. -/
def LeyBolaC : Prop :=
  ∀ {L U : ℝ}, 0 < L → 0 < U → 0 < radioC L U ∧ 0 < radioT L U ∧
    ∀ {n : ℕ} {y : Indice n → ℝ} {t : ℂ}, 0 < n →
      (∀ i, Real.exp (y i) ∈ Set.Icc L U) → ‖t‖ ≤ radioT L U →
      (∀ z, bolaC (radioC L U) z → bolaC (radioC L U) (pasoC y t z)) ∧
      (∀ z w, bolaC (radioC L U) z → bolaC (radioC L U) w →
        ∀ d : ℝ, 0 ≤ d → (∀ i, ‖z i - w i‖ ≤ d) →
          ∀ i, ‖pasoC y t z i - pasoC y t w i‖ ≤ d / 2)

def LeyDiscoC : Prop :=
  ∃ R T : ℝ, 0 < R ∧ 0 < T ∧ ∀ {n : ℕ} {x : Tabla n} {t : ℂ}, 0 < n →
    Exacta x → ‖t‖ ≤ T → ∃! z, bolaC R z ∧ pasoC (levanta x) t z = z

end
end ReinasMomentos
