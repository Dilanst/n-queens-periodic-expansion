import ReinasFila.BaseMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Dos órdenes con el mismo prefijo conservan el conjunto revelado. -/
def LeyFilasIguales : Prop :=
  ∀ {n t : ℕ} {π σ : OrdenFila n}, (∀ i : Fin n, i.val < t → π i = σ i) →
    filasRuta π t = filasRuta σ t

/-- La legalidad y todos los frenos hasta la altura de observación usan el
prefijo. No hace falta saber qué fila sigue ni conocer sus pesos. -/
def LeyTramoIgual : Prop :=
  ∀ {n t : ℕ} {X : Proceso n} {D : DatosTC n} {π σ : OrdenFila n} {b ρ : ℝ},
    X.desvio = totalTC D → ∀ (a : Historia n), a.1 ≤ t →
    (∀ i : Fin n, i.val < t → π i = σ i) →
    (a ∈ tramoReal π ((para X b ρ).F π) t ↔ a ∈ tramoReal σ ((para X b ρ).F σ) t)

/-- La razón para conservar la fibra es la igualdad de cada producto,
incluso si se anula algún factor. La altura puede ser menor que t. -/
def LeyProbIgual : Prop :=
  ∀ {n t : ℕ} {X : Proceso n} {π σ : OrdenFila n}, Previsible X → t ≤ n →
    ∀ (a : Historia n), a.1 ≤ t → (∀ i : Fin n, i.val < t → π i = σ i) →
    probRuta π (rutaPeso X π) a = probRuta σ (rutaPeso X σ) a

def LeyOrigenIgual : Prop :=
  ∀ {n t : ℕ} {X : Proceso n} {D : DatosTC n} {π σ : OrdenFila n} {b ρ : ℝ},
    X.desvio = totalTC D → Previsible X → t < n → ∀ (v : Vista n), v.1.1 = t →
    (∀ i : Fin n, i.val < t → π i = σ i) →
    origenFila X b ρ t v π = origenFila X b ρ t v σ

/-- El integrando del promedio por filas coincide para cada r fijada,
aunque las dos permutaciones escojan filas siguientes diferentes. -/
def LeyFilaIgual : Prop :=
  ∀ {n t : ℕ} {X : Proceso n} {π σ : OrdenFila n}, Previsible X → t < n →
    ∀ (z : Posicion n) (f : Vista n → ℝ), (∀ i : Fin n, i.val < t → π i = σ i) →
    ∀ r : Fin n, fila X π t z f r = fila X σ t z f r

end
end ReinasFila
