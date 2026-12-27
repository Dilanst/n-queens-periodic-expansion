import ReinasCoste.CosteMeta

/-!
# Enunciados: las dos cotas de grafos de lem:cost y lo que se sigue de ellas (L2b y L2c)

`CotaRango` y `CobroExtremos` están enunciados en
`Base.lean`. Aquí se enuncian como teoremas por demostrar, junto con la finitud de los diagramas de cada coste
y los enunciados que dependían de ellas, ya sin hipótesis.
-/

namespace ReinasCoste

open Finset

/-! ## Las dos cotas -/

/-- L2b: la cota de rango de la prueba de lem:cost, 𝔯 ≥ 2(q − p) + Σ μ(b_i). -/
def LeyRango : Prop := CotaRango

/-- L2c: el cobro de extremos, 2k ≥ Σ D_i + 3f − x_b + x_d salvo en un grupo cerrado sin marca ni campo. -/
def LeyCobro : Prop := CobroExtremos

/-! ## Finitud -/

/-- Hay un número finito de diagramas válidos y conexos de cada coste. -/
def LeyFinitud : Prop :=
  ∀ j : ℤ, {D : Diagrama | D.Valido ∧ D.Conexo ∧ D.coste = j}.Finite

/-- U_j y V_j son sumas finitas sobre los diagramas de coste j, sin marca y con una marca. -/
def LeySumasFinitas : Prop :=
  ∀ (j : ℕ) (T : Tablero),
    (∃ s : Finset Diagrama, (∀ D, D ∈ s ↔ D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = j) ∧
      U j T = ∑ D ∈ s, valor T D) ∧
    (∃ s : Finset Diagrama, (∀ D, D ∈ s ↔ D.Valido ∧ D.Conexo ∧ D.marca ≠ none ∧ D.coste = j) ∧
      V j T = ∑ D ∈ s, valor T D)

/-! ## Los enunciados, sin hipótesis -/

/-- lem:cost en coste cero: todo diagrama conexo cuesta al menos 0, los de coste cero son los dobles
cerrados y los marcados cuestan al menos 1. -/
def LeyCosteCeroFinal : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo →
    0 ≤ D.coste ∧ (D.coste = 0 → ∃ S, Cubica S ∧ D = dobleCerrado S) ∧ (D.marca ≠ none → 1 ≤ D.coste)

/-- eq:size para coste positivo. -/
def LeyTamanoFinal : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → 1 ≤ D.coste →
    (D.q : ℤ) + 2 * D.f + 2 * ((D.xb : ℤ) + D.xd) ≤ 4 * D.coste ∧
    (D.k : ℤ) + ((D.xb : ℤ) + D.xd) ≤ 5 * D.coste

/-- 𝓑₀ = U₀ = −3/2 Σ x_e² y V₀ = 0. -/
def LeyB0Final : Prop :=
  ∀ T : Tablero,
    B 0 T = U 0 T ∧ V 0 T = 0 ∧ B 0 T = -(3 / 2) * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2

/-- La cláusula de B₀ de `DatosArranque` de la parte del predictor: con x = s·p, B₀ = −(3/2)·s Σ_i s Σ_j p². -/
def LeyB0PredictorFinal : Prop :=
  ∀ (T : Tablero) (s : ℝ) (p : Fin T.n → Fin T.n → ℝ),
    (∀ i j, T.x i j = s * p i j) → B 0 T = -(3 / 2) * (s * ∑ i, s * ∑ j, (p i j) ^ 2)

/-! ## Controles -/

open ReinasPF in
/-- La cota de rango es exacta en cada doble cerrado, y el cobro se cumple en el segundo ejemplo. -/
def ControlGrafos : Prop :=
  (∀ S, Cubica S → 20 * ((dobleCerrado S).rango : ℤ) =
      40 * (((dobleCerrado S).q : ℤ) - (dobleCerrado S).p) +
        ∑ g ∈ (dobleCerrado S).grupos, mu20 ((dobleCerrado S).b g)) ∧
  2 * (ejemplo2.k : ℤ) ≥ ∑ g ∈ ejemplo2.grupos, salidas g.card (ejemplo2.b g) + 3 * ejemplo2.f -
    ejemplo2.xb + ejemplo2.xd

end ReinasCoste
