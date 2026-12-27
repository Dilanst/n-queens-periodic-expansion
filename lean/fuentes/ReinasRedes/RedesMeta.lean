import ReinasRedes.Base

/-!
# Enunciados de las redes de casillas de coste uno

Los coeficientes 8, −9/2, 1/2 y 1/2 vienen de la enumeración; aquí se certifica la geometría de cada tipo, sus dominios, la escala y las cotas.
-/

namespace ReinasRedes
open Finset

/-! ## Identidades y parámetros

En cada tipo, un diagrama representativo: sus identidades equivalen a la parametrización. El número de
parámetros libres da el rango r = 2q − libres y el coste j = r − q = 1. -/

/-- Tres sitios en una casilla: rango 4, coste 4 − 3 = 1. -/
def LeyUna : Prop :=
  ∀ r₁ c₁ r₂ c₂ r₃ c₃ : ℤ, (r₁ = r₂ ∧ r₂ = r₃ ∧ c₁ = c₂ ∧ c₂ = c₃) ↔
    ∃ a x : ℤ, r₁ = a ∧ c₁ = x ∧ r₂ = a ∧ c₂ = x ∧ r₃ = a ∧ c₃ = x

/-- Dos dobles: los sitios 1 y 2 en una casilla, 3 y 4 en otra, y 1 y 3 en la misma línea αr + βc, con
(α, β) = (1, 0) fila, (0, 1) columna, (1, −1) diferencia o (1, 1) suma. Rango 5, coste 5 − 4 = 1. -/
def LeyDoble : Prop :=
  ∀ α β : ℤ, (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = -1) ∨ (α = 1 ∧ β = 1) →
  ∀ r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄ : ℤ,
    (r₁ = r₂ ∧ c₁ = c₂ ∧ r₃ = r₄ ∧ c₃ = c₄ ∧ α * r₁ + β * c₁ = α * r₃ + β * c₃) ↔
    ∃ a x h : ℤ, r₁ = a ∧ c₁ = x ∧ r₂ = a ∧ c₂ = x ∧
      r₃ = a + h * β ∧ c₃ = x - h * α ∧ r₄ = a + h * β ∧ c₄ = x - h * α

/-- Cuadrado de ejes. Sitios 1 y 4 con puertos R, C, D; sitios 2 y 3 con R, C, A. Identidades: filas 1–2 y
3–4, columnas 1–3 y 2–4, diferencia 1–4 y suma 2–3. Rango 5, coste 1. -/
def LeyCuadrado : Prop :=
  ∀ r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄ : ℤ,
    (r₁ = r₂ ∧ r₃ = r₄ ∧ c₁ = c₃ ∧ c₂ = c₄ ∧ r₁ - c₁ = r₄ - c₄ ∧ r₂ + c₂ = r₃ + c₃) ↔
    ∃ a x h : ℤ, r₁ = a ∧ c₁ = x ∧ r₂ = a ∧ c₂ = x + h ∧ r₃ = a + h ∧ c₃ = x ∧
      r₄ = a + h ∧ c₄ = x + h

/-- Rombo. Columna 1–4, fila 2–3, diferencias 1–2 y 3–4, sumas 1–3 y 2–4. Rango 5, coste 1. -/
def LeyRombo : Prop :=
  ∀ r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄ : ℤ,
    (c₁ = c₄ ∧ r₂ = r₃ ∧ r₁ - c₁ = r₂ - c₂ ∧ r₁ + c₁ = r₃ + c₃ ∧ r₄ - c₄ = r₃ - c₃ ∧
      r₄ + c₄ = r₂ + c₂) ↔
    ∃ a x h : ℤ, r₁ = a ∧ c₁ = x ∧ r₂ = a - h ∧ c₂ = x - h ∧ r₃ = a - h ∧ c₃ = x + h ∧
      r₄ = a - 2 * h ∧ c₄ = x

/-! ## Dominios y casillas leídas -/

/-- Los índices del cuadrado son los (a, x, h) con las cuatro esquinas en el tablero, con b = a + h. -/
def LeyDominioCuadrado : Prop :=
  ∀ (n : ℕ) (a x h : ℤ),
    (0 ≤ a ∧ a < n ∧ 0 ≤ x ∧ x < n ∧ 0 ≤ a + h ∧ a + h < n ∧ 0 ≤ x + h ∧ x + h < n) ↔
    ∃ y ∈ indicesCuadrado n, ((y.1 : ℕ) : ℤ) = a ∧ ((y.2.1 : ℕ) : ℤ) = x ∧ ((y.2.2 : ℕ) : ℤ) = a + h

/-- La red del cuadrado lee las esquinas (a, x), (a, x + h), (a + h, x) y (a + h, x + h). -/
def LeyEsquinasCuadrado : Prop :=
  ∀ (n : ℕ) (y : Fin n × Fin n × Fin n), y ∈ indicesCuadrado n →
    let a : ℤ := (y.1 : ℕ); let x : ℤ := (y.2.1 : ℕ); let h : ℤ := ((y.2.2 : ℕ) : ℤ) - a
    (((casillaCuadrado n y 0).1 : ℕ) : ℤ) = a ∧ (((casillaCuadrado n y 0).2 : ℕ) : ℤ) = x ∧
    (((casillaCuadrado n y 1).1 : ℕ) : ℤ) = a ∧ (((casillaCuadrado n y 1).2 : ℕ) : ℤ) = x + h ∧
    (((casillaCuadrado n y 2).1 : ℕ) : ℤ) = a + h ∧ (((casillaCuadrado n y 2).2 : ℕ) : ℤ) = x ∧
    (((casillaCuadrado n y 3).1 : ℕ) : ℤ) = a + h ∧ (((casillaCuadrado n y 3).2 : ℕ) : ℤ) = x + h

/-- Los índices del rombo son los (a, x, h) con las cuatro casillas en el tablero, con b = a − 2h. -/
def LeyDominioRombo : Prop :=
  ∀ (n : ℕ) (a x h : ℤ),
    (0 ≤ a ∧ a < n ∧ 0 ≤ x ∧ x < n ∧ 0 ≤ a - 2 * h ∧ a - 2 * h < n ∧ 0 ≤ x - h ∧ x - h < n ∧
      0 ≤ x + h ∧ x + h < n) ↔
    ∃ y ∈ indicesRombo n, ((y.1 : ℕ) : ℤ) = a ∧ ((y.2.1 : ℕ) : ℤ) = x ∧ ((y.2.2 : ℕ) : ℤ) = a - 2 * h

/-- La red del rombo lee (a, x), (a − 2h, x), (a − h, x − h) y (a − h, x + h), salvo el orden de las dos
últimas, que depende del signo de h. -/
def LeyEsquinasRombo : Prop :=
  ∀ (n : ℕ) (y : Fin n × Fin n × Fin n), y ∈ indicesRombo n →
    let a : ℤ := (y.1 : ℕ); let x : ℤ := (y.2.1 : ℕ); let b : ℤ := (y.2.2 : ℕ)
    let m : ℤ := (a + b) / 2; let s : ℤ := |a - b| / 2
    (((casillaRombo n y 0).1 : ℕ) : ℤ) = a ∧ (((casillaRombo n y 0).2 : ℕ) : ℤ) = x ∧
    (((casillaRombo n y 1).1 : ℕ) : ℤ) = b ∧ (((casillaRombo n y 1).2 : ℕ) : ℤ) = x ∧
    (((casillaRombo n y 2).1 : ℕ) : ℤ) = m ∧ (((casillaRombo n y 2).2 : ℕ) : ℤ) = x - s ∧
    (((casillaRombo n y 3).1 : ℕ) : ℤ) = m ∧ (((casillaRombo n y 3).2 : ℕ) : ℤ) = x + s ∧
    a - b = 2 * (a - m) ∧ (s = a - m ∨ s = m - a)

/-- La segunda casilla de los dobles está en la línea de la familia F por (i, j); en la fila y en la columna
cualquier t sirve, y en las diagonales los índices son exactamente los que la dejan en el tablero. -/
def LeyDominioDoble : Prop :=
  ∀ (F : Fin 4) (n : ℕ) (y : Fin n × Fin n × Fin n), y ∈ indicesDoble F n →
    let i : ℤ := (y.1 : ℕ); let j : ℤ := (y.2.1 : ℕ)
    let i' : ℤ := ((segundaDoble F n y).1 : ℕ); let j' : ℤ := ((segundaDoble F n y).2 : ℕ)
    (F.val = 0 → i' = i) ∧ (F.val = 1 → j' = j) ∧ (F.val = 2 → i' - j' = i - j) ∧
    (F.val = 3 → i' + j' = i + j)

/-- Toda casilla de la línea de familia F por (i, j) aparece una sola vez como segunda casilla. -/
def LeyBiyeccionDoble : Prop :=
  ∀ (F : Fin 4) (n : ℕ) (i j : Fin n) (e : Fin n × Fin n),
    ((F.val = 0 → e.1 = i) ∧ (F.val = 1 → e.2 = j) ∧
      (F.val = 2 → (e.1 : ℤ) - e.2 = (i : ℤ) - j) ∧ (F.val = 3 → (e.1 : ℤ) + e.2 = (i : ℤ) + j)) ↔
    ∃! t : Fin n, (i, j, t) ∈ indicesDoble F n ∧ segundaDoble F n (i, j, t) = e

/-! ## Escala y cotas -/

/-- Cada red es n por su coeficiente por la suma de los productos de las masas P = V/n. -/
def LeyEscala : Prop :=
  ∀ (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ), 0 < n →
    redUna V n = (n:ℝ) * (8 * ∑ y ∈ indicesUna n, ∏ k : Fin 3,
      V n (casillaUna n y k).1 (casillaUna n y k).2 / n) ∧
    (∀ F : Fin 4, redDoble F V n = (n:ℝ) * ((-9/2) * ∑ y ∈ indicesDoble F n, ∏ k : Fin 4,
      V n (casillaDoble F n y k).1 (casillaDoble F n y k).2 / n)) ∧
    redCuadrado V n = (n:ℝ) * ((1/2) * ∑ y ∈ indicesCuadrado n, ∏ k : Fin 4,
      V n (casillaCuadrado n y k).1 (casillaCuadrado n y k).2 / n) ∧
    redRombo V n = (n:ℝ) * ((1/2) * ∑ y ∈ indicesRombo n, ∏ k : Fin 4,
      V n (casillaRombo n y k).1 (casillaRombo n y k).2 / n)

/-- Las cotas de `EntradaNewton.tabla` con L = 1. -/
def LeyCotas : Prop :=
  ∀ n : ℕ, ((indicesUna n).card : ℝ) ≤ 1 * (n:ℝ) ^ 2 ∧
    (∀ F : Fin 4, ((indicesDoble F n).card : ℝ) ≤ 1 * (n:ℝ) ^ 3) ∧
    ((indicesCuadrado n).card : ℝ) ≤ 1 * (n:ℝ) ^ 3 ∧ ((indicesRombo n).card : ℝ) ≤ 1 * (n:ℝ) ^ 3

/-! ## Controles -/

/-- Cardinales con n = 3: diagonales 1 + 4 + 9 + 4 + 1 = 19, cuadrados 19, rombos 9 + 2 = 11, filas 27. -/
def ControlCardinales : Prop :=
  (indicesDoble 0 3).card = 27 ∧ (indicesDoble 1 3).card = 27 ∧ (indicesDoble 2 3).card = 19 ∧
  (indicesDoble 3 3).card = 19 ∧ (indicesCuadrado 3).card = 19 ∧ (indicesRombo 3).card = 11

/-- Valores alterados que deben quedar refutados. -/
def ControlRefutado : Prop :=
  (indicesRombo 3).card ≠ 9 ∧ (indicesCuadrado 2).card ≠ 8 ∧ (indicesDoble 2 3).card ≠ 27

end ReinasRedes
