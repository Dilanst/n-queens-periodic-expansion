/-!
# Piloto · figuras de dos sitios cúbicos con una identidad y dos cruces directos

Enunciados. Las pruebas están en otros módulos.

Coordenadas enteras de casilla `(r, c)`. Etiquetas de las cuatro familias de líneas:
`R = r`, `C = c`, `D = r - c`, `A = r + c`.
-/

namespace ReinasFiguras

/-- Las cuatro familias de líneas. -/
inductive Fam where
  | R | C | D | A
  deriving DecidableEq, Repr

/-- Etiqueta de la línea de la familia `f` que pasa por la casilla `(r, c)`. -/
def Fam.val : Fam → Int → Int → Int
  | .R, r, _ => r
  | .C, _, c => c
  | .D, r, c => r - c
  | .A, r, c => r + c

/-- Orden fijo de las familias: R, C, D, A. -/
def Fam.idx : Fam → Nat
  | .R => 0
  | .C => 1
  | .D => 2
  | .A => 3

/-- Una figura. Familia común `x`. El sitio 1 tiene las patas `x`, `f1` y `f2`; el sitio 2, las
patas `x`, `g1` y `g2`. El cruce 1 une la línea `f1` del sitio 1 con la línea `g1` del sitio 2, y el
cruce 2 une la línea `f2` del sitio 1 con la línea `g2` del sitio 2. -/
structure Fig where
  x : Fam
  f1 : Fam
  g1 : Fam
  f2 : Fam
  g2 : Fam
  deriving DecidableEq, Repr

/-- Condiciones de una figura: patas distintas en cada sitio, cada cruce entre dos familias
distintas, y las dos patas libres del sitio 1 en el orden fijo, para que cada figura con sus
sitios etiquetados aparezca una sola vez. -/
def Fig.valida (F : Fig) : Bool :=
  decide (F.x ≠ F.f1) && decide (F.x ≠ F.f2) && decide (F.f1 ≠ F.f2) &&
  decide (F.x ≠ F.g1) && decide (F.x ≠ F.g2) && decide (F.g1 ≠ F.g2) &&
  decide (F.f1 ≠ F.g1) && decide (F.f2 ≠ F.g2) &&
  decide (F.f1.idx < F.f2.idx)

/-- Las cuatro familias en el orden fijo. -/
def familias : List Fam := [.R, .C, .D, .A]

/-- Las 4⁵ = 1024 quíntuplas de familias. -/
def todas : List Fig :=
  familias.foldr (fun x l1 =>
    familias.foldr (fun f1 l2 =>
      familias.foldr (fun g1 l3 =>
        familias.foldr (fun f2 l4 =>
          familias.foldr (fun g2 l5 => ⟨x, f1, g1, f2, g2⟩ :: l5) l4) l3) l2) l1) []

/-- Las figuras válidas. -/
def figuras : List Fig := todas.filter Fig.valida

/-- Una configuración: la raíz 1 en `(r1, c1)`, la raíz 2 en `(r2, c2)`, la casilla del cruce 1
en `(r3, c3)` y la casilla del cruce 2 en `(r4, c4)`. -/
structure Conf where
  r1 : Int
  c1 : Int
  r2 : Int
  c2 : Int
  r3 : Int
  c3 : Int
  r4 : Int
  c4 : Int

/-- La red de la figura: las configuraciones enteras con las dos raíces en la misma línea de la
familia común y cada casilla de cruce en la línea de su pata del sitio 1 y en la de su pata del
sitio 2. -/
abbrev Fig.Red (F : Fig) (v : Conf) : Prop :=
  F.x.val v.r1 v.c1 = F.x.val v.r2 v.c2 ∧
  F.f1.val v.r3 v.c3 = F.f1.val v.r1 v.c1 ∧
  F.g1.val v.r3 v.c3 = F.g1.val v.r2 v.c2 ∧
  F.f2.val v.r4 v.c4 = F.f2.val v.r1 v.c1 ∧
  F.g2.val v.r4 v.c4 = F.g2.val v.r2 v.c2

/-- Los seis pares de casillas distintas: 1 y 2 son las raíces; 3 y 4, las casillas de cruce. -/
inductive Par where
  | p12 | p13 | p14 | p23 | p24 | p34
  deriving DecidableEq, Repr

/-- Diferencia de filas o de columnas. -/
inductive Eje where
  | fila | col
  deriving DecidableEq, Repr

/-- Diferencia de coordenadas entre las dos casillas del par, por filas o por columnas. -/
def dif : Par → Eje → Conf → Int
  | .p12, .fila, v => v.r1 - v.r2
  | .p12, .col, v => v.c1 - v.c2
  | .p13, .fila, v => v.r1 - v.r3
  | .p13, .col, v => v.c1 - v.c3
  | .p14, .fila, v => v.r1 - v.r4
  | .p14, .col, v => v.c1 - v.c4
  | .p23, .fila, v => v.r2 - v.r3
  | .p23, .col, v => v.c2 - v.c3
  | .p24, .fila, v => v.r2 - v.r4
  | .p24, .col, v => v.c2 - v.c4
  | .p34, .fila, v => v.r3 - v.r4
  | .p34, .col, v => v.c3 - v.c4

/-- `g` es el contenido de la forma `φ` en la red de `F`, es decir, el generador no negativo de su
imagen: `g ≥ 0`, `g` divide todos los valores y algún valor es exactamente `g`. -/
def Contenido (F : Fig) (φ : Conf → Int) (g : Int) : Prop :=
  0 ≤ g ∧ (∀ v, F.Red v → g ∣ φ v) ∧ ∃ v, F.Red v ∧ φ v = g

/-- La figura tiene una diferencia de contenido tres. -/
def TieneTres (F : Fig) : Prop := ∃ k e, Contenido F (dif k e) 3

/-- El contenido máximo de las doce diferencias de la figura es `m`. -/
def MaxCont (F : Fig) (m : Int) : Prop :=
  (∃ k e, Contenido F (dif k e) m) ∧ ∀ k e g, Contenido F (dif k e) g → g ≤ m

/-- Exactamente `N` figuras tienen contenido máximo `m`. -/
def Reparto (m : Int) (N : Nat) : Prop :=
  ∃ l : List Fig, l.Nodup ∧ l.length = N ∧ ∀ F, F ∈ l ↔ F ∈ figuras ∧ MaxCont F m

/-! ## Enunciados -/

/-- E1. Hay 36 figuras. -/
def E1 : Prop := figuras.length = 36

/-- E2. Cada una de las doce diferencias de cada figura tiene contenido, y es a lo sumo tres. -/
def E2 : Prop := ∀ F ∈ figuras, ∀ k e, ∃ g, g ≤ 3 ∧ Contenido F (dif k e) g

/-- E3. El contenido es único. -/
def E3 : Prop :=
  ∀ (F : Fig) (φ : Conf → Int) (g h : Int), Contenido F φ g → Contenido F φ h → g = h

/-- E4. Ninguna diferencia tiene contenido cuatro o más. -/
def E4 : Prop := ∀ F ∈ figuras, ∀ k e g, Contenido F (dif k e) g → g ≤ 3

/-- E5. Exactamente doce figuras tienen una diferencia de contenido tres: cuatro con familia común
R, cuatro con C, dos con D y dos con A. -/
def E5 : Prop :=
  ∃ l : List Fig, l.Nodup ∧ l.length = 12 ∧ (∀ F, F ∈ l ↔ F ∈ figuras ∧ TieneTres F) ∧
    (l.filter (fun F => F.x == .R)).length = 4 ∧ (l.filter (fun F => F.x == .C)).length = 4 ∧
    (l.filter (fun F => F.x == .D)).length = 2 ∧ (l.filter (fun F => F.x == .A)).length = 2

/-- E6. El contenido tres sólo aparece entre las dos casillas de cruce. -/
def E6 : Prop := ∀ F ∈ figuras, ∀ k e, Contenido F (dif k e) 3 → k = .p34

/-- E7. Reparto por contenido máximo: 6 figuras con uno, 18 con dos y 12 con tres. -/
def E7 : Prop := Reparto 1 6 ∧ Reparto 2 18 ∧ Reparto 3 12

/-- El enunciado completo del piloto. -/
def Piloto : Prop := E1 ∧ E2 ∧ E3 ∧ E4 ∧ E5 ∧ E6 ∧ E7

end ReinasFiguras
