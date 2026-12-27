import ReinasTrayecto.Base

namespace ReinasTrayecto
open ReinasMascara Finset

/-- La forma cuadrática de los cruces con la proyección añadida. -/
def LeyRayleigh : Prop :=
  ∀ {r s : ℕ} (a : Fin s → Finset (Fin r)) (p : Fin s → ℝ) (g v : Fin r → ℝ),
    (∑ i, (∑ j, (cruce a univ p i j + g i*g j/(∑ k, g k ^ 2)) * v j) * v i) =
      energia a univ p v + (∑ i, g i * v i)^2 / (∑ i, g i ^ 2)

end ReinasTrayecto
