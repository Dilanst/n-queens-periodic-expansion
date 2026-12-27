import ReinasMascara.Base
namespace ReinasMascara
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

def valor (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (x : Fin s → ℝ) (v : Fin r → ℝ) :=
  (∑ i ∈ I, x i * (Real.exp (lectura a v i) - 1)) - ∑ j ∈ J, v j

/-- La minimización fuerza el equilibrio en todas las líneas activas tan pronto
como se excluya el borde de la caja. -/
def LeyMinimo : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {g : Fin r → ℝ} {δ γ : ℝ}, Banda a I J x g δ γ →
    ∃ v : Fin r → ℝ, calibre J g v ∧ (∀ j, |v j| ≤ 1/4) ∧ valor a I J x v ≤ 0 ∧
      ((∀ j, |v j| < 1/4) → ∀ j ∈ J, margen a I (cambia a x v) j = 1)

end
end ReinasMascara
