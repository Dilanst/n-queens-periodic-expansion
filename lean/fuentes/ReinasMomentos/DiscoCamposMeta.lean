import ReinasMomentos.DiscoComplejoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}


/-- Potencial y masa en las coordenadas de casilla y vacante. -/
def potencialC (y : Indice n → ℝ) (v : Indice n → ℂ) (i : Indice n) : ℂ :=
  (y i : ℂ) - proyC y v i

def masaC (y : Indice n → ℝ) (v : Indice n → ℂ) (i : Indice n) : ℂ :=
  (Real.exp (y i) : ℂ) * (1 + (v i - proyC y v i))

/-- Las pruebas en el espacio real de líneas sirven también para 
la parte real y la imaginaria por separado. -/
def CampoC (y : Indice n → ℝ) (t : ℂ) (v : Indice n → ℂ) : Prop :=
  (fun i => (potencialC y v i).re) ∈ espacioNewton n ∧
  (fun i => (potencialC y v i).im) ∈ espacioNewton n ∧
  (∀ a ∈ espacioNewton n,
    ∑ i, (masas n i : ℂ) * masaC y v i * (a i : ℂ) =
      ∑ i, (blancoNewton n i : ℂ) * (a i : ℂ)) ∧
  ∀ i, masaC y v i * (1 - t * (factorCelda i : ℂ) * masaC y v i)^3 =
    Complex.exp (potencialC y v i)

def LeyCamposC : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {t : ℂ}, 0 < n → Exacta x → ‖t‖ ≤ radioT bajo alto →
    let y := levanta x
    ∃! v, bolaC (radioC bajo alto) v ∧ CampoC y t v ∧
      ∀ i, ‖potencialC y v i - (y i : ℂ)‖ ≤ 1/2 ∧
        bajo/2 ≤ ‖masaC y v i‖ ∧ ‖masaC y v i‖ ≤ 2 * alto

end
end ReinasMomentos
