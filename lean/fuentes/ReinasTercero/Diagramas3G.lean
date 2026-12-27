import ReinasTercero.Diagramas3F

/-! # Los diagramas como armazones, 7: más comprobaciones finitas

Dos raíces libres con todos sus cruces; los dos cruces de las parejas que no son de las doce; y los extremos de
cada enlace, que se llevan a cualquier número par. -/
namespace ReinasTercero
open ReinasCoste

/-! ## 1. Dos raíces libres -/

def di_candDos : List (Fin 4 → ℤ) := [di_v 0 0 0 0,di_v 2 2 2 2,di_v 0 2 0 2,di_v 2 0 2 0,di_v 0 0 2 2,
  di_v 2 2 0 0,di_v 0 2 2 0,di_v 2 0 0 2,di_v 0 0 0 2,di_v 0 2 0 0,di_v 0 0 2 0,di_v 2 0 0 0,
  di_v (-2) (-2) (-2) 2,di_v (-2) 2 (-2) (-2),di_v 0 4 4 4,di_v 4 4 0 4,di_v 0 0 1 1,di_v 1 1 0 0,
  di_v 1 1 2 2,di_v 2 2 1 1]

/-- Todas las parejas de familias distintas. -/
def di_crDos : List (Fam × Fam) := [(.R,.C),(.R,.D),(.R,.A),(.C,.R),(.C,.D),(.C,.A),(.D,.R),(.D,.C),(.D,.A),
  (.A,.R),(.A,.C),(.A,.D)]

theorem di_enCrDos : ∀ X Y : Fam, X ≠ Y → (X,Y) ∈ di_crDos := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem di_movilDos : ∀ a ∈ di_vistas .dos di_crDos [], ∀ b ∈ di_vistas .dos di_crDos [],
    di_junta (di_ok .dos) di_candDos a b := by decide

/-! ## 2. Dos cruces entre dos raíces en una línea -/

/-- Con cruce directo basta la paridad de la suma de las dos líneas, y sólo si son las dos oblicuas. -/
def di_okCruce (φ : Forma) (X Y : Fam) (w : Fin 4 → ℤ) : Prop :=
  X ≠ Y → (X = .D ∨ X = .A) → (Y = .D ∨ Y = .A) → (di_eje φ 0 X w + di_eje φ 1 Y w) % 2 = 0

instance di_decOkCruce (φ : Forma) (X Y : Fam) (w : Fin 4 → ℤ) : Decidable (di_okCruce φ X Y w) := by
  unfold di_okCruce; infer_instance

def di_candCruces : Fam → List (Fin 4 → ℤ)
  | .R => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 1 0 2 0,di_v 1 2 (-2) 0,di_v 1 0 (-1) 0,
      di_v 1 0 1 0]
  | .C => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 1 2 0,di_v 2 1 (-2) 0,di_v 0 1 (-1) 0,
      di_v 0 1 1 0]
  | .D => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 0 2 0,di_v 2 2 (-2) 0,di_v 0 0 1 0,
      di_v 0 0 (-2) 0,di_v 1 1 (-1) 0,di_v 1 1 1 0,di_v 2 2 (-1) 0,di_v (-2) (-2) 2 0,di_v 2 2 2 0,
      di_v 4 4 (-2) 0]
  | .A => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 2 2 0,di_v 2 0 (-2) 0,di_v 0 1 1 0,
      di_v 1 0 (-1) 0,di_v (-2) 0 2 0,di_v 0 (-2) (-2) 0,di_v 1 2 1 0,di_v 2 1 (-1) 0,di_v 2 4 2 0,
      di_v 4 2 (-2) 0]

/-- La línea común y los dos cruces son de una de las doce parejas, en uno u otro orden. -/
def di_enDoce (F X Y X' Y' : Fam) : Prop :=
  ∃ i, datosDoce i = (F,(X,Y),(X',Y')) ∨ datosDoce i = (F,(X',Y'),(X,Y))

instance di_decEnDoce (F X Y X' Y' : Fam) : Decidable (di_enDoce F X Y X' Y') := by
  unfold di_enDoce; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem di_movilCruces : ∀ F X Y X' Y' : Fam, Bueno F X Y X' Y' → X ≠ Y → X' ≠ Y' → ¬ di_enDoce F X Y X' Y' →
    ∀ a ∈ di_deCruce (.linea F) X Y, ∀ b ∈ di_deCruce (.linea F) X' Y',
      di_junta (fun w => di_okCruce (.linea F) X Y w ∧ di_okCruce (.linea F) X' Y' w) (di_candCruces F) a b :=
  by decide

/-! ## 3. Los extremos de un enlace -/

/-- Las líneas X de la raíz k e Y de la raíz l son la misma, o se llevan a (2, 0) y a (0, 2). -/
def di_llega (φ : Forma) (cand : List (Fin 4 → ℤ)) (k l : ℕ) (X Y : Fam) : Prop :=
  (X = Y ∧ ∀ i, di_eje φ k X (di_e i) = di_eje φ l Y (di_e i)) ∨
    (∃ w ∈ cand, di_eje φ k X w = 2 ∧ di_eje φ l Y w = 0 ∧ di_ok φ w) ∧
      ∃ w ∈ cand, di_eje φ k X w = 0 ∧ di_eje φ l Y w = 2 ∧ di_ok φ w

instance di_decLlega (φ : Forma) (cand : List (Fin 4 → ℤ)) (k l : ℕ) (X Y : Fam) :
    Decidable (di_llega φ cand k l X Y) := by
  unfold di_llega; infer_instance

def di_pasosUna : List (Fin 4 → ℤ) := [di_v 2 0 0 0,di_v 0 0 2 0,di_v 0 2 0 0,di_v 2 2 0 0,di_v 1 (-1) 0 0,
  di_v 1 1 0 0,di_v 0 (-2) 0 0,di_v (-2) 2 0 0,di_v 2 (-2) 0 0]

def di_pasosDos : List (Fin 4 → ℤ) := [di_v 0 0 2 0,di_v 2 0 0 0,di_v 0 0 0 2,di_v 0 2 0 0,di_v 2 2 2 2,
  di_v 1 (-1) 1 (-1),di_v 1 1 1 1,di_v 0 (-2) 0 (-2),di_v (-2) 2 (-2) 2,di_v 2 (-2) 2 (-2)]

def di_pasosLinea : List (Fin 4 → ℤ) := [di_v 2 0 0 0,di_v 0 0 2 0,di_v 0 2 0 0,di_v 2 2 0 0,di_v 0 2 (-2) 0,
  di_v 2 0 (-2) 0,di_v 2 2 (-2) 0,di_v 1 (-1) 0 0,di_v 1 1 0 0,di_v 0 (-2) 0 0,di_v (-2) 2 0 0,di_v 2 (-2) 0 0,
  di_v 0 0 (-2) 0,di_v 0 (-2) 2 0,di_v 0 0 1 0,di_v 1 1 (-1) 0,di_v 1 (-1) (-1) 0,di_v (-2) 2 2 0,
  di_v 2 (-2) (-2) 0]

set_option maxRecDepth 100000 in
theorem di_llegaUna : (∀ X Y : Fam, di_llega .una di_pasosUna 0 0 X Y) ∧
    ∀ X G : Fam, di_llega .una di_pasosUna 0 1 X G ∧ di_llega .una di_pasosUna 1 0 G X ∧
      di_llega .una di_pasosUna 1 1 G G := by decide

set_option maxRecDepth 100000 in
theorem di_llegaDos : ∀ k < 2, ∀ l < 2, ∀ X Y : Fam, di_llega .dos di_pasosDos k l X Y := by decide

set_option maxRecDepth 100000 in
theorem di_llegaLinea : ∀ F : Fam, ∀ k < 2, ∀ l < 2, ∀ X Y : Fam,
    di_llega (.linea F) di_pasosLinea k l X Y := by decide

end ReinasTercero
