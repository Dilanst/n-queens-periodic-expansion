import ReinasLeyHC2

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- Los pesos de las casillas se fijan antes de conocer la fila siguiente.
Basta la igualdad en las casillas de las cuatro líneas, sin comparar los demás pesos. -/
def Previsible (X : Proceso n) : Prop :=
  ∀ t < n, ∀ π σ : OrdenFila n, (∀ i : Fin n, i.val < t → π i = σ i) →
    ∀ z : Posicion n, ∀ r k : Fin n,
      X.masas π t z (cuatro r k) = X.masas σ t z (cuatro r k)

def columnasDe (π : OrdenFila n) (t : ℕ) (z : Posicion n) (r : Fin n) :=
  univ.filter fun k : Fin n => ∀ i ∈ filasRuta π t,
    k ≠ z i ∧ distancia r.val i.val ≠ distancia k.val (z i).val

def inserta (π : OrdenFila n) (t : ℕ) (z : Posicion n) (r k : Fin n) : Vista n :=
  ((t+1,Function.update z r k),fun i => if i.val < t then some (π i)
    else if i.val = t then some r else none)

def fila (X : Proceso n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (f : Vista n → ℝ)
    (r : Fin n) : ℝ :=
  ∑ k ∈ columnasDe π t z r, X.masas π t z (cuatro r k) * f (inserta π t z r k)

def origenFila (X : Proceso n) (b ρ : ℝ) (t : ℕ) (v : Vista n) (π : OrdenFila n) : ℝ :=
  if v.1 ∈ tramoReal π ((para X b ρ).F π) t ∧ vista π v.1 = v then
    ((tablero X b ρ).peso ⟨π,v.1⟩ : ℝ) else 0

def carga (X : Proceso n) (b ρ : ℝ) (t : ℕ) (v : Vista n) (f : Vista n → ℝ) : ℝ :=
  ∑ y ∈ fibraHC (tablero X b ρ) t v, ((tablero X b ρ).peso y : ℝ) * f ((tablero X b ρ).leer y)

def LeyInserta : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (ht : t < n) (z : Posicion n) (k : Fin n),
    inserta π t z (π ⟨t,ht⟩) k = vista π (t+1,coloca π t ht z k)

end
end ReinasFila
