import Init

/-! Tabla local auxiliar para tres átomos etiquetados. Los cuatro bits
corresponden a fila, columna y las dos diagonales. Sin datos de tableros. -/
namespace ReinasTriple.Puertos
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

def torre : List Nat := [3]
def pares : List Nat := [3,5,6,9,10,12]
def mayores : List Nat := [7,11,13,14,15]
def reina : List Nat := pares ++ mayores

def cuenta (x y z i : Nat) :=
  (x.testBit i).toNat + (y.testBit i).toNat + (z.testBit i).toNat

def factor : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | _ => 2

def peso (x y z : Nat) : Int :=
  let a := cuenta x y z 0
  let b := cuenta x y z 1
  let c := cuenta x y z 2
  let d := cuenta x y z 3
  if pares.contains x && pares.contains y && pares.contains z &&
     a != 3 && b != 3 && c != 3 && d != 3 then 0
  else factor a * factor b * factor c * factor d

def suma (A B C : List Nat) :=
  (A.map (fun x => (B.map (fun y => (C.map (peso x y)).sum)).sum)).sum

theorem sinReina : suma torre torre torre = 4 := by decide +kernel

theorem una :
    suma torre torre reina = 4 ∧ suma torre reina torre = 4 ∧
      suma reina torre torre = 4 := by decide +kernel

theorem dos :
    suma torre reina reina = 12 ∧ suma reina torre reina = 12 ∧
      suma reina reina torre = 12 := by decide +kernel

theorem tres : suma reina reina reina = 54 := by decide +kernel

theorem porSitios :
    suma pares pares pares = 24 ∧
    suma mayores pares pares = 54 ∧
    suma mayores mayores pares = -60 ∧
    suma mayores mayores mayores = 48 := by decide +kernel

end ReinasTriple.Puertos
