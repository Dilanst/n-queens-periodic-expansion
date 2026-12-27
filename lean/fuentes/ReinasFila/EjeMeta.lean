import ReinasFila.AtomosMeta
import ReinasFila.ColumnaMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


/-- Desviación de los dos conjuntos vivos frente a c + a (n-t)/n.
La referencia independiente del tiempo no se pierde al centrar. -/
def desvEje (φ ψ : Fin n → ℝ) (a d : ℝ) (v : Vista n) : ℝ :=
  ((∑ i, φ i) + ∑ j, ψ j) / n - saldo φ v - saldoCol ψ v - d - fraccion n v.1.1 * a

def LeyVivosEje : Prop :=
  ∀ {n : ℕ} (φ ψ : Fin n → ℝ) (a d : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    desvEje φ ψ a d (vista π (t,z)) =
      ((∑ r ∈ (filasRuta π t)ᶜ, φ r) + ∑ k ∈ ((filasRuta π t).image z)ᶜ, ψ k) / n -
        d - fraccion n t * a

def LeyCambioEje : Prop :=
  ∀ {n t : ℕ} (φ ψ : Fin n → ℝ) (a d : ℝ) (π : OrdenFila n), t < n →
    ∀ (z : Posicion n) (r k : Fin n), r ∈ (filasRuta π t)ᶜ → k ∈ columnasDe π t z r →
      cambio (desvEje φ ψ a d) (vista π (t,z)) (inserta π t z r k) = a - φ r - ψ k

def LeySumaEje : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ},
    t < n → Perfil π t z (X.masas π t z) C c γ →
    ∀ (φ ψ : Fin n → ℝ) (a d : ℝ),
      (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
        (cambio (desvEje φ ψ a d) (vista π (t,z))) r) =
        -(n:ℝ) * (desvEje φ ψ a d (vista π (t,z)) + d)

end
end ReinasFila
