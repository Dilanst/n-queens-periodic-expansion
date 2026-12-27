import ReinasFila.BaseMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- Al agrupar todos los hijos de un mismo orden reaparece el peso del padre. -/
def LeyConservaOrden : Prop :=
  ∀ {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (v : Vista n) (φ : OrdenFila n → ℝ),
    (∑ y ∈ fibraHC (tablero X b ρ) t v, ((tablero X b ρ).peso y : ℝ) * φ y.1) =
      ∑ π, origenFila X b ρ t v π * φ π

def LeyCaudal : Prop :=
  ∀ {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ v, (caudalHC (tablero X b ρ) t v : ℝ) =
      ∑ π, origenFila X b ρ t v π

/-- Promedio bajo la ley condicional de la fibra. La fila nueva se lee en el
orden del hijo. En la segunda igualdad la columna se lee con su peso físico. -/
def LeyUniforme : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (hn : t < n) (π : OrdenFila n) (a : Historia n), a.1 = t →
    ∀ φ : Fin n → ℝ,
      ((n-t : ℕ) : ℝ) * (∑ y ∈ fibraHC (tablero X b ρ) t (vista π a),
        ((tablero X b ρ).peso y : ℝ) * φ (y.1 ⟨t,hn⟩)) =
      (caudalHC (tablero X b ρ) t (vista π a) : ℝ) * ∑ r ∈ (filasRuta π t)ᶜ, φ r

def LeyMediaFila : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (π : OrdenFila n) (a : Historia n), a.1 = t →
    totalTC D π t a.2 < ρ → ∀ f : Vista n → ℝ,
      ((n-t : ℕ) : ℝ) * carga X b ρ t (vista π a) f =
      (caudalHC (tablero X b ρ) t (vista π a) : ℝ) *
        ∑ r ∈ (filasRuta π t)ᶜ, fila X π t a.2 f r

def LeyMediaCondicional : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (π : OrdenFila n) (a : Historia n), a.1 = t →
    totalTC D π t a.2 < ρ → llegaHC (tablero X b ρ) t (vista π a) → ∀ f : Vista n → ℝ,
      ArticuloA.RealFinita.media (nucleo (tablero X b ρ) t (vista π a)) f =
      (∑ r ∈ (filasRuta π t)ᶜ, fila X π t a.2 f r) / ((n-t : ℕ) : ℝ)

/-- La representación por una tabla de pesos en función de las líneas vivas
es una condición suficiente de previsibilidad. -/
def LeyDeMascara : Prop :=
  ∀ {n : ℕ} {X : Proceso n},
    (∀ t < n, ∀ π σ : OrdenFila n, ∀ z, vivas π t z = vivas σ t z →
      ∀ r k : Fin n, X.masas π t z (cuatro r k) = X.masas σ t z (cuatro r k)) →
      Previsible X
end
end ReinasFila
