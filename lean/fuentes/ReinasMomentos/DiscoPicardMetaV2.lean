import ReinasMomentos.DiscoComplejoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- Límite uniforme del esquema iniciado en cero, con el mismo radio 
en la variable y en el tamaño de las tablas. -/
def LeyPicardC : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {t : ℂ}, 0 < n → Exacta x → ‖t‖ ≤ radioT bajo alto →
    let f := pasoC (levanta x) t
    (∃! z, bolaC (radioC bajo alto) z ∧ f z = z) ∧
    (∀ k, bolaC (radioC bajo alto) (f^[k] 0)) ∧
    ∀ z, bolaC (radioC bajo alto) z → f z = z →
      ∀ k i, ‖z i - f^[k] 0 i‖ ≤ radioC bajo alto * (1/2 : ℝ)^k

def LeyLinealC : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (y : Indice n → ℝ) (z w : Indice n → ℂ) (a b : ℂ),
    proyC y (fun i => a * z i + b * w i) = fun i => a * proyC y z i + b * proyC y w i

/-- v2 explicita el dominio de y, z y w en LeyLinealC.
Se añade la representación matricial punto a punto. -/
def LeyMatrizC : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (y : Indice n → ℝ), ∃ A : Indice n → Indice n → ℂ,
      ∀ z i, proyC y z i = ∑ j, A i j * z j

end
end ReinasMomentos
