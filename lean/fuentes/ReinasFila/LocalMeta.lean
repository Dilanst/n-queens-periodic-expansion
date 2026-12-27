import ReinasFila.SumaMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- Toda arista de una fibra aún activa inserta en la fila actual. La igualdad
con la vista dada también conserva la posición del padre. -/
def LeyArista : Prop :=
  ∀ {n t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ : ℝ}, X.desvio = totalTC D →
    ∀ (hn : t < n) (v : Vista n), radioVista D v < ρ →
    ∀ y ∈ fibraHC (tablero X b ρ) t v,
    v = vista y.1 (t,v.1.2) ∧ ParcialLegal y.1 t v.1.2 ∧
      sinSalida y.1 ((para X b ρ).F y.1) t v.1.2 ∧
      ∃ k ∈ columnas y.1 t hn v.1.2, y.2 = (t+1,coloca y.1 t hn v.1.2 k)

def cambio (F : Vista n → ℝ) (x y : Vista n) := (n:ℝ) * (F y - F x)

/-- Los dos controles físicos sólo se piden sobre padres legales no detenidos.
La deriva se toma con signo antes de acotar, sobre filas y columnas juntas. -/
structure PorCasillas {ι : Type} (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ totalTC D 1 0 id
  domina : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z →
    ∃ i, totalTC D π t z ≤ |F i (vista π (t,z))|
  salto : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
    ∀ r ∈ (filasRuta π t)ᶜ, ∀ k ∈ columnasDe π t z r,
      |cambio (F i) (vista π (t,z)) (inserta π t z r k)| ≤ B
  deriva : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (F i) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * (A * totalTC D π t z)

def LeyDesdeCasillas : Prop :=
  ∀ {n J : ℕ} {ι : Type} {X : Proceso n} {D : DatosTC n}
    {b ρ C c γ U A B : ℝ} {F : ι → Vista n → ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    PorCasillas D X b ρ F A B → ActivoTC D X b ρ F A B

end
end ReinasFila
