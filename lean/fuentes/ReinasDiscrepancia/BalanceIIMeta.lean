import ReinasDiscrepancia.RectasMeta
import ReinasDiscrepancia.MasasMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

abbrev Caja (p : ℕ) := (Bool → Fin p) × (Bool → Fin p)

structure DatosTC (n : ℕ) where
  p : ℕ
  eje : ℕ → Bool × Fin p
  esquina : Fin n → Fin p
  indice : ℕ → Finset ℕ → Fin p
  N : Mezcla (Bool × Fin p) 1 2
  R : Patron → Mezcla (Caja p) 12 1
  F : ℕ → Mezcla (Fin p) 3 1
  oblicua : ℕ → ReinasTrayecto.Particion

def caja (D : DatosTC n) (x : Cuadro n) : Caja D.p :=
  (D.esquina ∘ x.1, D.esquina ∘ x.2)

def ejes (n : ℕ) (L : Finset ℕ) := L.filter (fun j => j < 2*n)

def marginal (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  errorPart (ejes n (vivas π t z)) D.eje n (referencia D.N (fraccion n t))

def parcela (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (T : Patron) :=
  errorPart (cuadros n (vivas π t z) T) (caja D) (n^4)
    (referencia (D.R T) (fraccion n t))

def comun (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  marginal D π t z + ∑ T, parcela D π t z T

def LeyBalance : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) {π : OrdenFila n} {z : Posicion n}, t < n →
  ParcialLegal π (t+1) z →
  marginal D π (t+1) z ≤ marginal D π t (restringe π t z) + 4/n ∧
  (∀ T, parcela D π (t+1) z T ≤ parcela D π t (restringe π t z) T + 24/n) ∧
  comun D π (t+1) z ≤ comun D π t (restringe π t z) + 388/n

end
end ReinasDiscrepancia

