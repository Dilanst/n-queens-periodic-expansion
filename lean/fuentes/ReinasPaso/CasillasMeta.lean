import ReinasPaso.HistoriaMeta

namespace ReinasPaso
open ReinasEstabilidad ReinasExistencia Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- La fila siguiente sólo debe evitar las columnas y diagonales de las ya leídas. -/
def columnas (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) :=
  univ.filter fun c : Fin n => ∀ i ∈ filasRuta π t,
    c ≠ z i ∧ distancia (π ⟨t,h⟩).val i.val ≠ distancia c.val (z i).val

def coloca (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) (c : Fin n) : Posicion n :=
  Function.update z (π ⟨t,h⟩) c

def LeyCasillasHijos : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n),
    ParcialLegal π t z →
    sigueHijos π t z = (columnas π t h z).image (coloca π t h z)

def LeyColocaLee : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) (c : Fin n),
    coloca π t h z c (π ⟨t,h⟩) = c

end
end ReinasPaso
