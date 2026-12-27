import ReinasDiscrepancia.BalanceIIMeta
import ReinasDiscrepancia.EjesMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

def activaTC (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (j : ℕ) :=
  if j < 2*n then errorPart (tramoD π t z j) (D.indice j) n
    (referencia (D.F j) (fraccion n t))
  else difLinea (D.oblicua j) π t z j

def congelada (D : DatosTC n) (π : OrdenFila n) : ℕ → Posicion n → ℕ → ℝ
  | 0,z,j => activaTC D π 0 z j
  | t+1,z,j => if j ∈ vivas π (t+1) z then activaTC D π (t+1) z j
      else congelada D π t (restringe π t z) j

def lineas (n : ℕ) := range (6*n) \ {2*n,4*n}

def pico (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (insert 0 (S.image f)).max' (insert_nonempty _ _)

def totalTC (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  comun D π t z + pico (lineas n) (congelada D π t z)

def restantes (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  comun D π t z + pico ((lineas n).filter fun j => j < 2*n ∨ j ∉ vivas π t z)
    (congelada D π t z)

def LeyCongela : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) {π : OrdenFila n} {z : Posicion n}, t < n →
    ParcialLegal π (t+1) z → ∀ j,
    congelada D π (t+1) z j ≤ congelada D π t (restringe π t z) j + 6/n

def LeyTotal : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) {π : OrdenFila n} {z : Posicion n}, t < n →
    ParcialLegal π (t+1) z →
    totalTC D π (t+1) z ≤ totalTC D π t (restringe π t z) + 394/n

def LeyMonitorTC : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) {X : Proceso n} (b : ℝ), X.desvio = totalTC D →
    Nonempty (Monitor X b 394)
end
end ReinasDiscrepancia

