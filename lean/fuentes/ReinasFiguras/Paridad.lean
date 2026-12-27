import ReinasFiguras.Enunciados

/-!
# Paridad directa · enunciados

Anchuras de las 36 figuras de dos sitios cúbicos con una identidad y dos cruces directos, para la paridad directa. Las pruebas están en otros módulos. Usa sin cambios las definiciones de `ReinasFiguras/Enunciados.lean`.
-/

namespace ReinasFiguras

/-- Un patrón: posiciones de la raíz 2 y de las casillas de cruce 1 y 2 con paso uno, cuando la raíz 1
está en el origen. -/
structure Patron where
  r2 : Int
  c2 : Int
  r3 : Int
  c3 : Int
  r4 : Int
  c4 : Int
  deriving DecidableEq, Repr

/-- El mismo patrón con el paso cambiado de signo. -/
def Patron.opuesto (P : Patron) : Patron := ⟨-P.r2, -P.c2, -P.r3, -P.c3, -P.r4, -P.c4⟩

/-- La configuración con la raíz 1 en `(tr, tc)` y paso `s`. -/
def Conf.desde (tr tc s : Int) (P : Patron) : Conf :=
  ⟨tr, tc, tr + s * P.r2, tc + s * P.c2, tr + s * P.r3, tc + s * P.c3, tr + s * P.r4, tc + s * P.c4⟩

/-- La red de la figura es exactamente la de las traslaciones de los múltiplos enteros del patrón. -/
def Parametriza (F : Fig) (P : Patron) : Prop :=
  ∀ v, F.Red v ↔ ∃ tr tc s, v = Conf.desde tr tc s P

/-- Filas que recorren las cuatro casillas del patrón con paso uno. -/
def Patron.anchoF (P : Patron) : Int :=
  max (max 0 P.r2) (max P.r3 P.r4) - min (min 0 P.r2) (min P.r3 P.r4)

/-- Columnas que recorren las cuatro casillas del patrón con paso uno. -/
def Patron.anchoC (P : Patron) : Int :=
  max (max 0 P.c2) (max P.c3 P.c4) - min (min 0 P.c2) (min P.c3 P.c4)

/-- La figura tiene anchuras `a` en filas y `b` en columnas: con paso `s`, sus cuatro casillas recorren
`a·|s|` filas y `b·|s|` columnas. -/
def Anchos (F : Fig) (a b : Int) : Prop :=
  ∃ P, Parametriza F P ∧ P.anchoF = a ∧ P.anchoC = b

/-- Intercambio de las dos raíces, con las patas libres del nuevo sitio 1 en el orden fijo. -/
def Fig.intercambio (F : Fig) : Fig :=
  if F.g1.idx < F.g2.idx then ⟨F.x, F.g1, F.f1, F.g2, F.f2⟩ else ⟨F.x, F.g2, F.f2, F.g1, F.f1⟩

/-- Exactamente `N` figuras tienen anchuras `a` y `b`, en cualquier orden, con `nR`, `nC`, `nD` y `nA`
de familia común R, C, D y A. -/
def Clase (a b : Int) (N nR nC nD nA : Nat) : Prop :=
  ∃ l : List Fig, l.Nodup ∧ l.length = N ∧
    (∀ F, F ∈ l ↔ F ∈ figuras ∧ (Anchos F a b ∨ Anchos F b a)) ∧
    (l.filter (fun F => F.x == .R)).length = nR ∧ (l.filter (fun F => F.x == .C)).length = nC ∧
    (l.filter (fun F => F.x == .D)).length = nD ∧ (l.filter (fun F => F.x == .A)).length = nA

/-! ## Enunciados -/

/-- Q1. Cada figura tiene un patrón. -/
def Q1 : Prop := ∀ F ∈ figuras, ∃ P, Parametriza F P

/-- Q2. El patrón es único salvo el signo del paso. -/
def Q2 : Prop :=
  ∀ F ∈ figuras, ∀ P Q, Parametriza F P → Parametriza F Q → Q = P ∨ Q = P.opuesto

/-- Q3. Inventario de «Paridad directa» §3: doce figuras con anchuras 2 y 1 (R 2, C 2, D 4, A 4) y seis
con anchuras 2 y 2 (R 1, C 1, D 2, A 2). -/
def Q3 : Prop := Clase 2 1 12 2 2 4 4 ∧ Clase 2 2 6 1 1 2 2

/-- Q4. El contenido máximo de cada figura es su anchura mayor. -/
def Q4 : Prop := ∀ F ∈ figuras, ∀ m : Int, MaxCont F m ↔ ∃ a b, Anchos F a b ∧ max a b = m

/-- Q5. El intercambio de las raíces es una involución de las figuras que conserva las anchuras. -/
def Q5 : Prop :=
  ∀ F ∈ figuras, F.intercambio ∈ figuras ∧ F.intercambio.intercambio = F ∧
    ∀ a b, Anchos F a b ↔ Anchos F.intercambio a b

/-- El enunciado completo. -/
def ParidadDirecta : Prop := Q1 ∧ Q2 ∧ Q3 ∧ Q4 ∧ Q5

end ReinasFiguras
