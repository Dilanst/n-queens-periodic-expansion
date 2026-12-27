import ReinasTrayecto.Base

namespace ReinasTrayecto
open ReinasPaso ReinasEstabilidad Finset
noncomputable section
open scoped Classical

/-- El descenso se exige al sumar los órdenes que comparten la posición z. -/
def Testigo {n : ℕ} (D : Datos n) (q : OrdenFila n → ProbFila n) (A c : ℝ) :=
  ∃ V : OrdenFila n → Historia n → ℝ,
    (∀ π, V π (0,id) ≤ A) ∧
    (∀ π, ∀ a ∈ tramoReal π (D.F π) D.T,
      (if bueno D π a then (0:ℝ) else Real.exp (c*(n:ℝ))) ≤ V π a) ∧
    ∀ t < D.T, ∀ z : Posicion n,
      (∑ π : OrdenFila n, ∑ a ∈ (tramoReal π (D.F π) t).filter (fun a => a.2 = z),
        ((∑ y ∈ hijosReales π (D.F π) t a, probRuta π (q π) y * V π y) -
          probRuta π (q π) a * V π a)) ≤ 0

def LeyColaTestigo : Prop :=
  ∀ {n : ℕ} {D : Datos n} {q : OrdenFila n → ProbFila n} {A c : ℝ},
    Testigo D q A c →
    (∀ π, ∀ a ∈ tramoReal π (D.F π) D.T, 0 ≤ probRuta π (q π) a) →
      masaMala D q ≤ A * Real.exp (-c*(n:ℝ))

end
end ReinasTrayecto
