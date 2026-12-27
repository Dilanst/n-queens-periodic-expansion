import ReinasMascara.Base
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

/-- Acción en las líneas que permanecen vivas, con pesos de partida unidad. -/
def canon (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (w : Fin r → ℝ) :=
  (∑ i ∈ I, Real.exp (lectura a w i)) - (J.card:ℝ) - ∑ j ∈ J, w j

def esAccion (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (A : ℝ) : Prop :=
  ∃ w, equilibrioEn a I (fun i => Real.exp (lectura a w i)) J ∧ A = canon a I J w

/-- La acción equilibrada es independiente del representante de sus potenciales. -/
def LeyUnicaAccion : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {A B : ℝ}, (∀ i ∈ I, a i ⊆ J) → esAccion a I J A → esAccion a I J B → A = B

end
end ReinasMascara
