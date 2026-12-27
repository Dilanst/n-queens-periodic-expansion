import ReinasDiscrepancia
namespace ReinasLeyHC2
open ReinasDiscrepancia ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad
  ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n p : ℕ}

/-- Centros en el intervalo semiabierto [a,b). -/
def centrosInicial (n : ℕ) (a b : ℝ) := (univ : Finset (Fin n)).filter
  (fun i => a ≤ ((i.val:ℝ)+1/2)/n ∧ ((i.val:ℝ)+1/2)/n < b)

def indiceInicial {ι κ : Type} [DecidableEq κ] (S : Finset ι) (I : ι → κ) (k : κ) :=
  S.filter (fun e => I e = k)

/-- El recuento corresponde al mismo intervalo cuya longitud da el blanco.
Puede ser el recorte por el dominio de una oblicua. -/
def TramoInicial (n m : ℕ) (L : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ L = b-a ∧ m = (centrosInicial n a b).card

def productoInicial (L : Fin p → ℝ) (u : Caja p) :=
  (L (u.1 false) * L (u.1 true)) * (L (u.2 false) * L (u.2 true))

structure MallaInicial (D : DatosTC n) (π : OrdenFila n) (z : Posicion n)
    (L : Fin D.p → ℝ) : Prop where
  histograma : ∀ k, TramoInicial n (indiceInicial univ D.esquina k).card (L k)
  cajaUnidad : ∀ T u, referencia (D.R T) 1 u = productoInicial L u
  marginales : ∀ k, TramoInicial n
    (indiceInicial (ejes n (vivas π 0 z)) D.eje k).card (referencia D.N 1 k)
  axial : ∀ j ∈ lineas n, j < 2*n → ∀ k, TramoInicial n
    (indiceInicial (tramoD π 0 z j) (D.indice j) k).card (referencia (D.F j) 1 k)
  tamano : ∀ j ∈ lineas n, 2*n ≤ j → (D.oblicua j).p ≤ D.p
  oblicuas : ∀ j ∈ lineas n, 2*n ≤ j → ∀ k, TramoInicial n
    (indiceInicial (tramoD π 0 z j) (D.oblicua j).I k).card ((D.oblicua j).l k)

def LeyTramoInicial : Prop :=
  ∀ {n m : ℕ} {L : ℝ}, 0 < n → TramoInicial n m L →
    |(m:ℝ)/n-L| ≤ 2/n ∧ |(m:ℝ)/n| ≤ 1 ∧ |L| ≤ 1

def LeyHistogramaInicial : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (u : Caja D.p),
    observaOblicua univ (caja D) (n^4) u =
      productoInicial (observaOblicua univ D.esquina n) u

def LeyPrecioInicial : Prop :=
  ∀ {n : ℕ} {D : DatosTC n} {π : OrdenFila n} {z : Posicion n} {L : Fin D.p → ℝ},
    0 < n → MallaInicial D π z L →
      totalTC D π 0 z ≤ (6*(D.p:ℝ) + 128*(D.p:ℝ)^4 + 64) / n
end
end ReinasLeyHC2
