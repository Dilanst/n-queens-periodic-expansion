import ReinasTrayecto.Base

namespace ReinasTrayecto
open ReinasPaso ReinasEstabilidad ReinasExistencia Finset ReinasMascara
noncomputable section
open scoped Classical

/-- Las opciones del árbol son exactamente las casillas con las cuatro líneas libres. -/
def LeyPermite : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n) (c : Fin n),
    c ∈ columnas π t h z ↔ cuatro (π ⟨t,h⟩) c ⊆ libres π t z

/-- Leer la fila siguiente retira las cuatro líneas de la casilla elegida. -/
def LeyInserta : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n) (c : Fin n),
    libres π (t+1) (coloca π t h z c) = libres π t z \ cuatro (π ⟨t,h⟩) c

/-- Las dos primeras familias son las filas pendientes y las columnas aún sin usar. -/
def LeyEjesLibres : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    (libres π t z).filter (fun j => j < 2*n) =
      ((filasRuta π t)ᶜ.image (fun i : Fin n => i.val)) ∪
        (((filasRuta π t).image z)ᶜ.image (fun i : Fin n => n+i.val))

def LeyFilaViva : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n),
    (π ⟨t,h⟩).val ∈ libres π t z

end
end ReinasTrayecto
