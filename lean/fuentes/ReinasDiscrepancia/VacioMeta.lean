import ReinasDiscrepancia.CongelaIIMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

/-- Los cuatro motivos por los que un rectángulo puede ser excepcional. -/
def colision (x : Cuadro n) : Bool × Bool → Prop
  | (false,false) => x.1 false = x.1 true
  | (false,true) => x.2 false = x.2 true
  | (true,b) => idD (x.1 false) (x.2 b) = idD (x.1 true) (x.2 (!b))

def LeyExcepcionTC : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (z : Posicion n) (T : Patron),
    (univ \ cuadros n (vivas π 0 z) T).card ≤ 4 * n^3

def sinDescartar (D : DatosTC n) (T : Patron) :=
  errorPart univ (caja D) (n^4) (referencia (D.R T) 1)

def LeyInicioVacio : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (z : Posicion n) {a r f : ℝ},
    0 < n → 0 ≤ f → marginal D π 0 z ≤ a →
    (∀ T, sinDescartar D T ≤ r) →
    (∀ j ∈ lineas n, activaTC D π 0 z j ≤ f) →
    totalTC D π 0 z ≤ a + 16*r + f + 64/n
end
end ReinasDiscrepancia
