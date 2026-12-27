import ReinasTrayecto.SalidaMeta

namespace ReinasTrayecto
open Finset ReinasPaso

/-- Con una partición fija, la discrepancia cambia por las celdas retiradas
y por el cambio de los objetivos de cada tramo. -/
def LeyVariacion : Prop :=
  ∀ {n l : ℕ} {S T : Finset (Finset ℕ)} (I : Finset ℕ → Fin l) (F G : Fin l → ℝ),
    0 < n → T ⊆ S → (S \ T).card ≤ 3 →
    (∑ k, |observaOblicua T I n k - G k|) ≤
      (∑ k, |observaOblicua S I n k - F k|) + 3/(n:ℝ) + ∑ k, |F k - G k|

end ReinasTrayecto
