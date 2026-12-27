import ReinasDiscrepancia.CongelaIIMeta

namespace ReinasDiscrepancia
open ReinasEstabilidad

/-- El orden revelado y las columnas de las filas ya visitadas determinan
el valor, incluso cuando las posiciones difieren en las demás filas. -/
def LeyHistoriaTC : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) {π π' : OrdenFila n} {z z' : Posicion n},
    (∀ s : Fin n, s.val < t → π s = π' s) →
    (∀ i ∈ filasRuta π t, z i = z' i) →
    totalTC D π t z = totalTC D π' t z'

def LeyPrefijoTC : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) {π π' : OrdenFila n} (z : Posicion n),
    (∀ s : Fin n, s.val < t → π s = π' s) →
    totalTC D π t z = totalTC D π' t z

def LeyInicioTC : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π π' : OrdenFila n) (z z' : Posicion n),
    totalTC D π 0 z = totalTC D π' 0 z'

end ReinasDiscrepancia
