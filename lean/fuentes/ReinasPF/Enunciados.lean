import ReinasFiguras.Paridad

/-!
# El presupuesto general de Rango y los controles exactos de «Perfil y fibras»

Enunciados. Las pruebas están en otros módulos.

- **Parte G (Rango §3 y K2 §2).** Con la cuenta de coste, la cota de rango y el cobro
  de extremos como hipótesis, la aritmética que lleva a «q + 2f + 2x ≤ 4j, k + x ≤ 5j» y a las cotas de patas
  y de puertos, y la cuenta de h de K2. Fracciones por veinte: 20·μ(b) = (0, 10, 20, 25, 28).
- **Parte E («Perfil y fibras» §§4–6).** Colocaciones de una figura de
  anchuras a y b en un tablero n × n, con peso unidad: n² con paso cero y, para cada paso s ≥ 1 y sus dos
  signos, (n − a·s)₊·(n − b·s)₊ traslaciones. Fórmula cerrada para todo n en las cinco clases de anchuras de las
  36 figuras, contrastes de (9) a peso unidad, sumas sobre las 36 figuras, y los valores a peso unidad de (D1)
  y de b₃. Generaliza a todo n el control exacto (n = 1 a 36).

Usa sin cambios `Fig`, `figuras` y `Anchos`.
-/

namespace ReinasPF
open ReinasFiguras

/-! ## Parte G · el presupuesto de Rango §3 -/

/-- 20·μ(b), con μ(b) la media de min(2, L) para L uniforme en 0..b: (0, 1/2, 1, 5/4, 7/5). -/
def mu20 : Nat → Int
  | 0 => 0
  | 1 => 10
  | 2 => 20
  | 3 => 25
  | _ => 28

/-- Salidas reservadas a un grupo de multiplicidad a con b direcciones con vecina: (3 − b)₊ si es simple, una
si es repetido y no tiene vecina. -/
def salidas (a b : Nat) : Int := if a = 1 then max (3 - (b : Int)) 0 else if b = 0 then 1 else 0

/-- Ganancia de un grupo, por veinte: 20·(a − 2 + μ(b) + D/2). -/
def ganancia20 (a b : Nat) : Int := 20 * ((a : Int) - 2) + mu20 b + 10 * salidas a b

/-- Un esqueleto de una componente de coste j: sus grupos (multiplicidad a ≥ 1, direcciones con vecina b ≤ 4),
f nudos libres, k enlaces vestidos, marcas x_b por identidad y x_d por enlace, y el rango R, con la cuenta de
coste, la cota de rango y el cobro de extremos de §3 como hipótesis. -/
structure Esqueleto where
  grupos : List (Nat × Nat)
  f : Int
  k : Int
  xb : Int
  xd : Int
  R : Int
  j : Int
  validos : ∀ g ∈ grupos, 1 ≤ g.1 ∧ g.2 ≤ 4
  no_neg : 0 ≤ f ∧ 0 ≤ k ∧ 0 ≤ xb ∧ 0 ≤ xd
  marca : xb + xd ≤ 1
  coste : j = R - (grupos.map (fun g => (g.1 : Int))).sum - f + k + xb
  rango : 20 * R ≥ 40 * ((grupos.map (fun g => (g.1 : Int))).sum - grupos.length) +
    (grupos.map (fun g => mu20 g.2)).sum
  extremos : 2 * k ≥ (grupos.map (fun g => salidas g.1 g.2)).sum + 3 * f - xb + xd

/-- Número de sitios. -/
def Esqueleto.q (E : Esqueleto) : Int := (E.grupos.map (fun g => (g.1 : Int))).sum

/-- Marcas. -/
def Esqueleto.x (E : Esqueleto) : Int := E.xb + E.xd

/-- G1. La cota de §3: 20·j ≥ Σ 20·(a − 2 + μ(b) + D/2) + 10·(f + x). -/
def G1 : Prop :=
  ∀ E : Esqueleto, 20 * E.j ≥ (E.grupos.map (fun g => ganancia20 g.1 g.2)).sum + 10 * (E.f + E.x)

/-- G2. Cada grupo gana al menos un cuarto por sitio, y por tanto q + 2f + 2x ≤ 4j. -/
def G2 : Prop :=
  (∀ a b : Nat, 1 ≤ a → b ≤ 4 → ganancia20 a b ≥ 5 * a) ∧ ∀ E : Esqueleto, E.q + 2 * E.f + 2 * E.x ≤ 4 * E.j

/-- G3. k + x ≤ 5j. -/
def G3 : Prop := ∀ E : Esqueleto, E.k + E.x ≤ 5 * E.j

/-- G4. Las cotas holgadas de patas de nudo y de puertos: 4q + x + 2k ≤ 26j y 8q + 2x + 2k ≤ 42j. -/
def G4 : Prop :=
  ∀ E : Esqueleto, 4 * E.q + E.x + 2 * E.k ≤ 26 * E.j ∧ 8 * E.q + 2 * E.x + 2 * E.k ≤ 42 * E.j

/-- G5. La cuenta de h de K2 §2: la dimensión de suma d* = 2q − R + f + x_d es q + k + x_b + x_d − j. -/
def G5 : Prop := ∀ E : Esqueleto, 2 * E.q - E.R + E.f + E.xd = E.q + E.k + E.xb + E.xd - E.j

/-- G6. El grupo cerrado sin salidas, de coste q − 2: a partir de tres copias, q − 2 ≥ q/4. -/
def G6 : Prop := ∀ q : Int, 3 ≤ q → 4 * (q - 2) ≥ q

/-- La parte G. -/
def ParteG : Prop := G1 ∧ G2 ∧ G3 ∧ G4 ∧ G5 ∧ G6

/-! ## Parte E · las colocaciones a peso unidad -/

/-- Parte positiva. -/
def pos (x : Int) : Int := if 0 ≤ x then x else 0

/-- Σ_{s=1}^{N} g(s). -/
def sumaHasta : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | N + 1, g => sumaHasta N g + g (N + 1)

/-- Colocaciones de una figura de anchuras a (filas) y b (columnas) por unidad de paso en un tablero n × n:
n² con paso cero y, para cada paso s ≥ 1 y sus dos signos, (n − a·s)₊·(n − b·s)₊. -/
def colocaciones (a b n : Nat) : Int :=
  (n : Int) ^ 2 + 2 * sumaHasta n (fun s => pos ((n : Int) - a * s) * pos ((n : Int) - b * s))

/-- E1. Fórmulas cerradas para todo n en las cinco clases de anchuras. La definición es simétrica en a y b, así
que basta a ≥ b. -/
def E1 : Prop :=
  ∀ n : Nat,
    3 * colocaciones 1 1 n = 2 * (n : Int) ^ 3 + n ∧
    3 * colocaciones 2 2 n = (n : Int) ^ 3 + 2 * n ∧
    (n % 2 = 0 → 12 * colocaciones 2 1 n = 5 * (n : Int) ^ 3 + 4 * n) ∧
    (n % 2 = 1 → 12 * colocaciones 2 1 n = 5 * (n : Int) ^ 3 + 7 * n) ∧
    (n % 3 = 0 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 9 * n) ∧
    (n % 3 = 1 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 21 * n - 2) ∧
    (n % 3 = 2 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 21 * n + 2) ∧
    (n % 3 = 0 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 18 * n) ∧
    (n % 3 = 1 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 24 * n - 4) ∧
    (n % 3 = 2 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 24 * n + 4)

/-- 36·ℬ₂(1/g) para g = 1, 2, 3, con ℬ₂(t) = {t}² − {t} + 1/6: 6, −3 y −2. -/
def b2por36 : Nat → Int
  | 1 => 6
  | 2 => -3
  | 3 => -2
  | _ => 0

/-- Predicción de (9) a peso unidad para una figura de anchuras {a, b}, a ≥ b, en 36avos: dos caras (los dos
signos del paso), cada una con contenido g_P = a y masa J_P = 1 − b/a, dan como diferencia del coeficiente de n
entre las clases n ≡ 0 y n ≢ 0 módulo a el valor −g_P·J_P·(ℬ₂(0) − ℬ₂(1/a)) = −(a − b)·(ℬ₂(0) − ℬ₂(1/a)). -/
def contraste9 (a b : Nat) : Int := -((a : Int) - b) * (b2por36 1 - b2por36 a)

/-- E2. (9) a peso unidad frente a E1: las diferencias de los coeficientes de n entre clases, en 36avos. -/
def E2 : Prop :=
  contraste9 2 1 = 36 * 4 / 12 - 36 * 7 / 12 ∧
  contraste9 3 1 = 36 * 9 / 27 - 36 * 21 / 27 ∧
  contraste9 3 2 = 36 * 18 / 27 - 36 * 24 / 27 ∧
  contraste9 2 2 = 0 ∧ contraste9 1 1 = 0

/-- Contraste de paridad de una figura de anchuras a y b, en 36avos: el de (9) si su anchura mayor es dos, cero
si no. -/
def paridad36 (a b : Int) : Int := if max a b = 2 then contraste9 (max a b).toNat (min a b).toNat else 0

/-- Contraste de tercios de una figura de anchuras a y b, en 36avos: el de (9) si su anchura mayor es tres, cero
si no. -/
def tercios36 (a b : Int) : Int := if max a b = 3 then contraste9 (max a b).toNat (min a b).toNat else 0

/-- E3. Sumas sobre las 36 figuras, con cada figura en su clase de anchuras: los contrastes de paridad suman
−108/36 = −3 y los de tercios −128/36 = −32/9. -/
def E3 : Prop :=
  ∀ gp gt : Fig → Int,
    (∀ F ∈ figuras, ∀ a b, Anchos F a b → gp F = paridad36 a b ∧ gt F = tercios36 a b) →
      (figuras.map gp).sum = -108 ∧ (figuras.map gt).sum = -128

/-- E4. Valores a peso unidad, en 36avos, con la normalización de (D1) y de §4 de «Incidencias»: el término de
(−1)ⁿ es −1/4 de la suma de los contrastes de paridad, y b₃ es −1/2 de la de tercios. Coinciden con
J_ax/2 + J_ob para J_ax = J_ob = 1/2 (3/4) y con (8J_R + 4J_D)/3 para J_R = 1/3, J_D = 2/3 (16/9). -/
def E4 : Prop :=
  -(-108) / 4 = 27 ∧ 36 * 1 / 4 + 36 * 1 / 2 = 27 ∧
  -(-128) / 2 = 64 ∧ (8 * 12 + 4 * 24) / 3 = 64

/-- La parte E. -/
def ParteE : Prop := E1 ∧ E2 ∧ E3 ∧ E4

/-- El enunciado completo. -/
def PresupuestoYControles : Prop := ParteG ∧ ParteE

end ReinasPF
