import ReinasTrayecto.ProcesoMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

def precio (u : ℝ) := u + 2*u^2

/-- Los niveles logarítmicos pueden depender de la historia revelada.
El criterio suma sobre los órdenes antes de pedir el signo de la deriva.
La cota de salto sólo se pide por arriba. -/
def Deriva (D : Datos n) (q : OrdenFila n → ProbFila n) (A d : ℝ) :=
  ∃ (r : ℕ) (Y : Fin r → OrdenFila n → Historia n → ℝ),
    (∀ π, (∑ i, Real.exp (Y i π (0,id))) ≤ A) ∧
    (∀ π, ∀ a ∈ tramoReal π (D.F π) D.T, ¬bueno D π a →
      ∃ i, d*(n:ℝ) ≤ Y i π a) ∧
    (∀ i π, ∀ t < D.T, ∀ a ∈ tramoReal π (D.F π) t, ∀ y ∈ hijosReales π (D.F π) t a,
      Y i π y - Y i π a ≤ 1/2) ∧
    ∀ i, ∀ t < D.T, ∀ z : Posicion n,
      (∑ π : OrdenFila n, ∑ a ∈ (tramoReal π (D.F π) t).filter (fun a => a.2 = z),
        Real.exp (Y i π a) * ∑ y ∈ hijosReales π (D.F π) t a,
          probRuta π (q π) y * precio (Y i π y - Y i π a)) ≤ 0

def LeyPrecio : Prop :=
  ∀ x y : ℝ, y - x ≤ 1/2 → Real.exp y - Real.exp x ≤ Real.exp x * precio (y-x)

def LeyTestigo : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {b ρ C c γ U A d : ℝ},
    0 < ρ → Zona X J b ρ C c γ U →
    Deriva (para X b ρ) (rutaPeso X) A d → Testigo (para X b ρ) (rutaPeso X) A d

end
end ReinasTrayecto
