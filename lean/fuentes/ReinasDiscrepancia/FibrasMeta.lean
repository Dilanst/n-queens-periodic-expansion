import ReinasTrayecto
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

abbrev Nivel (n : ℕ) := OrdenFila n → Historia n → ℝ

def padres (D : Datos n) (t : ℕ) (z : Posicion n) (π : OrdenFila n) :=
  (tramoReal π (D.F π) t).filter fun a => a.2 = z

def instantes (D : Datos n) (t : ℕ) (z : Posicion n) (F : Nivel n) :=
  univ.biUnion (fun π => (padres D t z π).image (F π))

def fibra (D : Datos n) (t : ℕ) (z : Posicion n) (F : Nivel n) (x : ℝ) (G : Nivel n) :=
  ∑ π, ∑ a ∈ (padres D t z π).filter (fun a => F π a = x), G π a

def momentoHijos (D : Datos n) (q : OrdenFila n → ProbFila n) (t : ℕ)
    (F : Nivel n) (k : ℕ) : Nivel n := fun π a =>
  ∑ y ∈ hijosReales π (D.F π) t a, probRuta π (q π) y * (F π y - F π a)^k

/-- Control de los saltos antes de aplicar la exponencial. La compensación se
pide en cada fibra de los valores ya observados, nunca por orden futuro. -/
def MomentosTC (D : Datos n) (q : OrdenFila n → ProbFila n) (A d : ℝ) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Nivel n) (s h L : ℝ),
    0 < s ∧ s*L ≤ 1/2 ∧ (r:ℝ) * Real.exp (-(s*h)*n) ≤ A ∧
    (∀ i π, F i π (0,id) ≤ 0) ∧
    (∀ π, ∀ a ∈ tramoReal π (D.F π) D.T, ¬bueno D π a →
      ∃ i, (h + d/s)*(n:ℝ) ≤ F i π a) ∧
    (∀ i π, ∀ t < D.T, ∀ a ∈ tramoReal π (D.F π) t, ∀ y ∈ hijosReales π (D.F π) t a,
      F i π y - F i π a ≤ L) ∧
    ∀ i, ∀ t < D.T, ∀ z : Posicion n, ∀ x ∈ instantes D t z (F i),
      fibra D t z (F i) x (momentoHijos D q t (F i) 1) +
        2*s*fibra D t z (F i) x (momentoHijos D q t (F i) 2) ≤ 0

def LeyFibras : Prop :=
  ∀ {n t : ℕ} (D : Datos n) (z : Posicion n) (F G : Nivel n) (w : ℝ → ℝ),
    (∑ π, ∑ a ∈ padres D t z π, w (F π a) * G π a) =
      ∑ x ∈ instantes D t z F, w x * fibra D t z F x G

def LeyMomentosTC : Prop :=
  ∀ {n : ℕ} {D : Datos n} {q : OrdenFila n → ProbFila n} {A d : ℝ},
    MomentosTC D q A d → Deriva D q A d
end
end ReinasDiscrepancia
