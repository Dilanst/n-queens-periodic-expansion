import ReinasTercero.Diagramas3F

/-! # Los diagramas como armazones, 6 bis: dos raíces en una línea, con un cruce

La comprobación más larga, en su propio archivo: las dos casillas y el cruce de una línea de cada una, en las
cuatro familias de la línea común. -/
namespace ReinasTercero
open ReinasCoste

def di_candLinea : Fam → List (Fin 4 → ℤ)
  | .R => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 0 2 0,di_v 0 2 (-2) 0,di_v 0 0 4 0,
      di_v 0 2 (-4) 0,di_v 2 (-2) 4 0,di_v 2 4 (-4) 0,di_v 2 0 (-2) 0,di_v 2 0 2 0]
  | .C => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 0 2 0,di_v 2 0 (-2) 0,di_v 0 0 4 0,
      di_v 2 0 (-4) 0,di_v (-2) 2 4 0,di_v 4 2 (-4) 0,di_v 0 2 (-2) 0,di_v 0 2 2 0]
  | .D => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 0 2 0,di_v 2 2 (-2) 0,di_v 0 0 1 0,
      di_v 0 0 (-2) 0,di_v 1 1 (-1) 0,di_v 1 1 1 0,di_v 2 2 (-1) 0,di_v (-2) (-2) 2 0,di_v 2 2 2 0,
      di_v 4 4 (-2) 0]
  | .A => [di_v 0 0 0 0,di_v 2 2 0 0,di_v 0 2 0 0,di_v 2 0 0 0,di_v 0 2 2 0,di_v 2 0 (-2) 0,di_v 1 1 (-1) 0,
      di_v 1 1 1 0,di_v 0 2 1 0,di_v 2 0 (-1) 0,di_v (-2) 0 2 0,di_v 0 (-2) (-2) 0,di_v 2 4 2 0,
      di_v 4 2 (-2) 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem di_movilLinea : ∀ F X Y : Fam, ∀ a ∈ di_vistas (.linea F) [(X,Y)] [],
    ∀ b ∈ di_vistas (.linea F) [(X,Y)] [], di_junta (di_ok (.linea F)) (di_candLinea F) a b := by decide

end ReinasTercero
