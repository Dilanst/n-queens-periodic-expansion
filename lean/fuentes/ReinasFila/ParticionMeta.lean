import ReinasFila.BaseMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
variable {n t : ℕ}

def LeyParticionEjes : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (σ : Bool × Fin D.p → ℝ),
    (∑ i, σ i * observaOblicua (ejes n (vivas π t z)) D.eje n i) =
      ((∑ r ∈ (filasRuta π t)ᶜ, σ (D.eje r.val)) +
        ∑ k ∈ ((filasRuta π t).image z)ᶜ, σ (D.eje (n+k.val))) / (n:ℝ)

def LeyParticionBlanco : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (x : ℝ) (σ : Bool × Fin D.p → ℝ),
    (∑ i, σ i * referencia D.N x i) =
      (∑ i, σ i * D.N.w i 0) + x * (∑ i, σ i * D.N.w i 1)

def LeySoporteMarginal : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    ∃ σ : Bool × Fin D.p → ℝ, (∀ i, |σ i| ≤ 1) ∧
      marginal D π t z = (∑ i, σ i *
        (observaOblicua (ejes n (vivas π t z)) D.eje n i - referencia D.N (fraccion n t) i))

end
end ReinasFila
