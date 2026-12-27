import ReinasFila.BaseMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def LeyMargenFila : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ},
    Perfil π t z q C c γ → ∀ φ : Fin n → ℝ,
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k) * φ r) =
      ∑ r ∈ (filasRuta π t)ᶜ, φ r

def LeyMargenCol : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ : ℝ},
    Perfil π t z q C c γ → ∀ φ : Fin n → ℝ,
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k) * φ k) =
      ∑ k ∈ ((filasRuta π t).image z)ᶜ, φ k

end
end ReinasFila
