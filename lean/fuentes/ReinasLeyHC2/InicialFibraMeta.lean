import ReinasLeyHC2.InicialMeta
import GeometriaDeLaFibra
namespace ReinasLeyHC2
open ReinasDiscrepancia ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad
  ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n p : ℕ}
open ArticuloA.Historias ArticuloA.Trayectoria.E2

/-- En el predictor hay un hueco de relleno por cada una de las familias
oblicuas. En HC2 sus índices empiezan en cero, sin relleno. -/
def lineaHC2 {n : ℕ} (a : Bool) (j : ArticuloA.Historias.Indice n) :=
  (if a then 4*n else 2*n) + (j.val+1)

def piezaHC2 {n : ℕ} (e : ArticuloA.Cell n) := cuatro e.1 e.2

def LeyIndiceInicial : Prop :=
  ∀ {n : ℕ} (e : ArticuloA.Cell n),
    (idD e.1 e.2).val = lines e 2 + 1 ∧ (idA e.1 e.2).val = lines e 3 + 1

/-- Igualdad de sumas con pesos arbitrarios. El recorte depende sólo de
las líneas vivas en el instante t. -/
def LeyFibraHC2 : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (a : Bool) (j : ArticuloA.Historias.Indice n)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (w : Finset ℕ → ℝ),
    (∑ S ∈ tramoD π t z (lineaHC2 a j), w S) =
    ∑ i : Fin (longitudFibra n j.val),
      let S := piezaHC2 (celdaFibra hn a j i).val
      if S ⊆ vivas π t z then w S else 0
end
end ReinasLeyHC2
