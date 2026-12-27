import ReinasMascara

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

def enumera {α : Type} (S : Finset α) (i : Fin S.card) : α := (S.equivFin.symm i).val

def libres (π : OrdenFila n) (t : ℕ) (z : Posicion n) : Finset ℕ :=
  range (6*n) \ (filasRuta π t).biUnion (fun i => cuatro i (z i))

/-- Ambos oblicuos tienen índices de 1 a 2n-1 en el tablero original.
Los índices cero de relleno de la notación Fin (2*n) se eliminan en vivas. -/
def vivas (π : OrdenFila n) (t : ℕ) (z : Posicion n) : Finset ℕ :=
  libres π t z \ {2*n,4*n}

def atomos (n : ℕ) (L : Finset ℕ) : Finset (Finset ℕ) :=
  (((univ : Finset (Fin n × Fin n)).image (fun p => cuatro p.1 p.2)) ∪
    (range (6*n) |>.filter (fun j => 2*n ≤ j) |>.image (fun j => {j}))).filter (fun x => x ⊆ L)

def reduce (L S : Finset ℕ) := univ.filter (fun j => enumera L j ∈ S)
def inc (n : ℕ) (L : Finset ℕ) (t : Fin (atomos n L).card) :=
  reduce L (enumera (atomos n L) t)

def valor (n : ℕ) (L : Finset ℕ) := elegida (inc n L) univ univ

def accion (π : OrdenFila n) : ProbFila n := fun t z => valor n (vivas π t z)

end
end ReinasTrayecto
