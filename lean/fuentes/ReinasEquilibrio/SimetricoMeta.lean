import ReinasEquilibrio.Minimo

namespace ReinasEquilibrio
open ReinasEnergia Finset Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ}

/-- La elección del testigo en la caja puede respetar la trasposición de ejes. -/
def LeySimetrico := ∀ n : ℕ, 128 ≤ n → ∃ x : Tabla n, Minimo x ∧ x.r = x.c

end
end ReinasEquilibrio
