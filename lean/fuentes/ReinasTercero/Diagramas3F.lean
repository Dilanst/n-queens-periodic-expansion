import ReinasTercero.Doce

/-! # Los diagramas como armazones, 6: la parte finita

En las cuatro coordenadas de `Forma.casilla` están las etiquetas libres; con una raíz, la tercera es la etiqueta
de un nudo libre o de la marca. Una vista es una forma entera de ellas con el valor que tiene que tomar un
desplazamiento para dejar quieta una cara. Aquí se comprueba, forma por forma, que dos vistas no proporcionales
se dejan quietas a la vez con un desplazamiento que mueve un número par todas las líneas oblicuas. -/
namespace ReinasTercero
open ReinasCoste

/-! ## 1. Vistas -/

/-- Un vector de cuatro enteros. -/
def di_v (a b c d : ℤ) (i : Fin 4) : ℤ := match i with | 0 => a | 1 => b | 2 => c | 3 => d

/-- Los vectores de la base. -/
def di_e (i : Fin 4) : Fin 4 → ℤ := fun j => if j = i then 1 else 0

/-- La casilla donde se cortan la línea l de X y la línea m de Y, multiplicada por q: (q, fila, columna). -/
def di_cel : Fam → Fam → ℤ → ℤ → ℤ × ℤ × ℤ
  | .R, .C, l, m => (1,l,m)
  | .C, .R, l, m => (1,m,l)
  | .R, .D, l, m => (1,l,l-m)
  | .D, .R, l, m => (1,m,m-l)
  | .R, .A, l, m => (1,l,m-l)
  | .A, .R, l, m => (1,m,l-m)
  | .C, .D, l, m => (1,l+m,l)
  | .D, .C, l, m => (1,l+m,m)
  | .C, .A, l, m => (1,m-l,l)
  | .A, .C, l, m => (1,l-m,m)
  | .D, .A, l, m => (2,l+m,m-l)
  | .A, .D, l, m => (2,l+m,l-m)
  | _, _, _, _ => (1,0,0)

/-- La línea F de la raíz k. Con una sola raíz, la segunda es la etiqueta libre. -/
def di_eje (φ : Forma) (k : ℕ) (F : Fam) (w : Fin 4 → ℤ) : ℤ :=
  if φ = .una ∧ k = 1 then w 2 else idx F (φ.casilla k w).1 (φ.casilla k w).2

abbrev di_Vista := ((Fin 4 → ℤ) → ℤ) × ℤ

/-- Las cuatro caras de una casilla dada por q y sus dos formas. -/
def di_deCasilla (q : ℤ) (f g : (Fin 4 → ℤ) → ℤ) : List di_Vista := [(f,0),(f,2*q),(g,0),(g,2*q)]

/-- Las de la casilla de la raíz k. -/
def di_deRaiz (φ : Forma) (k : ℕ) : List di_Vista :=
  di_deCasilla 1 (fun w => (φ.casilla k w).1) fun w => (φ.casilla k w).2

/-- Las del cruce de la línea X de la raíz 0 con la línea Y de la raíz 1. -/
def di_deCruce (φ : Forma) (X Y : Fam) : List di_Vista :=
  di_deCasilla (di_cel X Y 0 0).1 (fun w => (di_cel X Y (di_eje φ 0 X w) (di_eje φ 1 Y w)).2.1)
    fun w => (di_cel X Y (di_eje φ 0 X w) (di_eje φ 1 Y w)).2.2

/-- Las del rango de la etiqueta libre. -/
def di_deRango : Fam → List di_Vista
  | .R => [(fun w => w 2,0),(fun w => w 2,2)]
  | .C => [(fun w => w 2,0),(fun w => w 2,2)]
  | .D => [(fun w => w 2,-2),(fun w => w 2,2)]
  | .A => [(fun w => w 2,0),(fun w => w 2,4)]

/-- Las vistas de una forma, con los cruces `cr` y las caras `ra` de la etiqueta libre. -/
def di_vistas (φ : Forma) (cr : List (Fam × Fam)) (ra : List di_Vista) : List di_Vista :=
  (List.range φ.raices).flatMap (di_deRaiz φ) ++ ra ++ cr.flatMap fun p => di_deCruce φ p.1 p.2

/-- Dos formas proporcionales. -/
def di_prop (a b : (Fin 4 → ℤ) → ℤ) : Prop := ∀ i j : Fin 4, a (di_e i) * b (di_e j) = a (di_e j) * b (di_e i)

instance di_decProp (a b : (Fin 4 → ℤ) → ℤ) : Decidable (di_prop a b) := by unfold di_prop; infer_instance

/-- Todas las casillas suben un número par de filas y columnas en total, y la etiqueta libre, un número par: así
todas las líneas oblicuas se mueven un número par. -/
def di_ok (φ : Forma) (w : Fin 4 → ℤ) : Prop :=
  (∀ k < φ.raices, ((φ.casilla k w).1 + (φ.casilla k w).2) % 2 = 0) ∧ (φ = .una → w 2 % 2 = 0)

instance di_decOk (φ : Forma) (w : Fin 4 → ℤ) : Decidable (di_ok φ w) := by unfold di_ok; infer_instance

/-- Dos vistas se cumplen a la vez con uno de los desplazamientos de una lista, o son proporcionales. -/
def di_junta (ok : (Fin 4 → ℤ) → Prop) (cand : List (Fin 4 → ℤ)) (a b : di_Vista) : Prop :=
  (∃ w ∈ cand, a.1 w = a.2 ∧ b.1 w = b.2 ∧ ok w) ∨ di_prop a.1 b.1

instance di_decJunta (ok : (Fin 4 → ℤ) → Prop) [DecidablePred ok] (cand : List (Fin 4 → ℤ)) (a b : di_Vista) :
    Decidable (di_junta ok cand a b) := by unfold di_junta; infer_instance

/-! ## 2. Una raíz con una etiqueta -/

def di_candUna : List (Fin 4 → ℤ) := [di_v 0 0 0 0,di_v 2 0 2 0,di_v 0 2 (-2) 0,di_v 2 2 4 0,di_v 2 2 2 0,
  di_v 2 2 0 0,di_v 0 0 2 0,di_v 0 2 2 0,di_v 2 0 0 0,di_v (-2) 4 (-2) 0,di_v (-2) (-2) 0 0,di_v 2 0 (-2) 0,
  di_v 0 0 4 0,di_v 4 (-2) 2 0,di_v 4 4 4 0,di_v (-1) 1 0 0,di_v 1 1 0 0,di_v 1 (-3) (-2) 0,di_v 0 0 (-2) 0,
  di_v (-2) 0 2 0,di_v (-2) 2 0 0,di_v 2 (-2) 0 0,di_v 3 3 (-2) 0,di_v 3 3 2 0,di_v (-4) 0 4 0,di_v 0 (-4) 4 0]

/-- Los cruces de la casilla con la etiqueta de la familia G. -/
def di_crUna (G : Fam) : List (Fam × Fam) := [(.R,G),(.C,G),(.D,G),(.A,G)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem di_movilUna : ∀ G : Fam, ∀ a ∈ di_vistas .una (di_crUna G) (di_deRango G),
    ∀ b ∈ di_vistas .una (di_crUna G) (di_deRango G), di_junta (di_ok .una) di_candUna a b := by decide

/-! ## 3. Cuatro raíces, sin enlaces -/

def di_candCuatro : Bool → List (Fin 4 → ℤ)
  | false => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 0 2 0,di_v 2 0 (-2) 0,di_v (-2) 2 2 0,
      di_v 4 2 (-2) 0,di_v 0 0 1 0,di_v (-1) 1 (-1) 0,di_v (-1) 1 1 0,di_v 2 0 (-1) 0]
  | true => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 0 2 0,di_v 2 2 (-2) 0,di_v 0 2 0 0,di_v 2 0 0 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem di_movilCuatro : ∀ t : Bool, ∀ a ∈ di_vistas (.cuatro t) [] [], ∀ b ∈ di_vistas (.cuatro t) [] [],
    di_junta (di_ok (.cuatro t)) (di_candCuatro t) a b := by decide

end ReinasTercero
