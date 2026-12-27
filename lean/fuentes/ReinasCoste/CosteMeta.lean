import ReinasCoste.Base

/-!
# Enunciados: el término de coste cero de lem:cost (L2a)

`CotaRango` y `CobroExtremos` son las dos cotas de grafos de la prueba de
lem:cost; aquí son hipótesis de los enunciados que las usan, y quedan para L2b y L2c. El resto no tiene
hipótesis externas.
-/

namespace ReinasCoste

open Finset

/-- Un conjunto de tres o cuatro familias: las direcciones posibles de un sitio. -/
abbrev Cubica (S : Finset Fam) : Prop := S.card = 3 ∨ S.card = 4

/-! ## El doble cerrado -/

/-- Cada doble cerrado es un diagrama válido y conexo de rango 2, un grupo, sin nudos libres, campo ni marca, y
coste cero. -/
def LeyDobleCerrado : Prop :=
  ∀ S : Finset Fam, Cubica S →
    (dobleCerrado S).Valido ∧ (dobleCerrado S).Conexo ∧ (dobleCerrado S).rango = 2 ∧
    (dobleCerrado S).p = 1 ∧ (dobleCerrado S).f = 0 ∧ (dobleCerrado S).k = 0 ∧
    (dobleCerrado S).xb = 0 ∧ (dobleCerrado S).xd = 0 ∧ (dobleCerrado S).coste = 0

/-- Su valor: el signo de |S| identidades, el divisor 2! y la suma de los cuadrados de las masas. -/
def LeyValorDoble : Prop :=
  ∀ (T : Tablero) (S : Finset Fam), Cubica S →
    valor T (dobleCerrado S) = (-1) ^ S.card / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2

/-- Cuatro ternas de signo −1 y una cuaterna de signo +1, con divisor 2!: −3/2 Σ x_e². -/
def LeySumaDobles : Prop :=
  ∀ T : Tablero, ∑ S ∈ (univ : Finset (Finset Fam)).filter Cubica, valor T (dobleCerrado S) =
    -(3 / 2) * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2

/-! ## Grupos -/

/-- La parte interna de la cota de rango: las diferencias dentro de los grupos dan 2(q − p) ecuaciones
independientes. -/
def LeyRangoInterno : Prop :=
  ∀ D : Diagrama, 2 * ((D.q : ℤ) - D.p) ≤ D.rango

/-- Un grupo cerrado sin marca ni enlace del campo: no tiene nudos libres, tiene al menos dos sitios, cuesta al
menos q − 2, y con dos sitios es un doble cerrado. -/
def LeyGrupoCerrado : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → D.p = 1 → D.k = 0 → D.marca = none →
    D.f = 0 ∧ 2 ≤ D.q ∧ (D.q : ℤ) - 2 ≤ D.coste ∧
    (D.q = 2 → ∃ S, Cubica S ∧ D = dobleCerrado S)

/-! ## Coste cero y tamaño, con las dos cotas de grafos -/

/-- Todo diagrama conexo tiene coste ≥ 0; los de coste cero son los dobles cerrados; los marcados cuestan al
menos uno. -/
def LeyCosteCero : Prop :=
  CotaRango → CobroExtremos → ∀ D : Diagrama, D.Valido → D.Conexo →
    0 ≤ D.coste ∧ (D.coste = 0 → ∃ S, Cubica S ∧ D = dobleCerrado S) ∧
    (D.marca ≠ none → 1 ≤ D.coste)

/-- eq:size: q + 2f + 2x_* ≤ 4j y k + x_* ≤ 5j para coste positivo. -/
def LeyTamano : Prop :=
  CotaRango → CobroExtremos → ∀ D : Diagrama, D.Valido → D.Conexo → 1 ≤ D.coste →
    (D.q : ℤ) + 2 * D.f + 2 * ((D.xb : ℤ) + D.xd) ≤ 4 * D.coste ∧
    (D.k : ℤ) + ((D.xb : ℤ) + D.xd) ≤ 5 * D.coste

/-! ## B₀ -/

/-- lem:cost en coste cero: B₀ = U₀ = −3/2 Σ x_e², y V₀ = 0. -/
def LeyB0 : Prop :=
  CotaRango → CobroExtremos → ∀ T : Tablero,
    B 0 T = U 0 T ∧ V 0 T = 0 ∧ B 0 T = -(3 / 2) * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2

/-- La cláusula de B₀ en la normalización de la parte del predictor: con x = s·p, B₀ = −(3/2)·s Σ_i s Σ_j p², que es
`mediaCelda s (fun i j => (p i j)^2)` desplegada. -/
def LeyB0Predictor : Prop :=
  CotaRango → CobroExtremos → ∀ (T : Tablero) (s : ℝ) (p : Fin T.n → Fin T.n → ℝ),
    (∀ i j, T.x i j = s * p i j) → B 0 T = -(3 / 2) * (s * ∑ i, s * ∑ j, (p i j) ^ 2)

/-- eq:marked-products para j = 1 y 2: B₁ = U₁ + V₁ y B₂ = U₂ + V₂ − V₁²/2. -/
def LeyMarcadas : Prop :=
  ∀ T : Tablero, B 1 T = U 1 T + V 1 T ∧ B 2 T = U 2 T + V 2 T - (1 / 2) * (V 1 T) ^ 2

/-- La cuenta de la potencia: s^{2q−𝔯} s^{−q} s^f s^{−k} s^{−x_b} = s^{−j}. -/
def LeyEscala : Prop :=
  ∀ (D : Diagrama) (s : ℝ), s ≠ 0 →
    s ^ (2 * (D.q : ℤ) - D.rango) * s ^ (-(D.q : ℤ)) * s ^ (D.f : ℤ) * s ^ (-(D.k : ℤ)) *
      s ^ (-(D.xb : ℤ)) = s ^ (-D.coste)

/-! ## Controles -/

open ReinasPF in
/-- Controles. El segundo ejemplo es válido y conexo, de rango 2 y un enlace del campo, cuesta
uno y vale ½ Σ x_e² d(D_e, D_e). El doble cerrado no cumple el cobro de extremos: la excepción es necesaria. -/
def ControlCoste : Prop :=
  ejemplo2.Valido ∧ ejemplo2.Conexo ∧ ejemplo2.rango = 2 ∧ ejemplo2.k = 1 ∧ ejemplo2.coste = 1 ∧
  (∀ T : Tablero, valor T ejemplo2 =
    1 / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 * T.d (T.linea .D e) (T.linea .D e)) ∧
  (∀ S, Cubica S → ¬ (2 * ((dobleCerrado S).k : ℤ) ≥
    ∑ g ∈ (dobleCerrado S).grupos, salidas g.card ((dobleCerrado S).b g) + 3 * (dobleCerrado S).f -
      (dobleCerrado S).xb + (dobleCerrado S).xd))

end ReinasCoste
