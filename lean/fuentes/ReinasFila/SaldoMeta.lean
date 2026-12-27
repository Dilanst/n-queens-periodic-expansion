import ReinasLeyHC2

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
variable {n t : ℕ}

/-- Suma normalizada de las etiquetas visibles. No consulta el orden futuro. -/
def saldo (φ : Fin n → ℝ) (v : Vista n) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin n => ∃ j, v.2 j = some i), φ i) / n

def LeySaldoVista : Prop :=
  ∀ {n : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n) (a : Historia n),
    saldo φ (vista π a) = (∑ i ∈ filasRuta π a.1, φ i) / n

def LeySaltoSaldo : Prop :=
  ∀ {n t : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n) (hn : t < n) (z z' : Posicion n),
    (n : ℝ) * (saldo φ (vista π (t+1,z')) - saldo φ (vista π (t,z))) =
      φ (π ⟨t,hn⟩)

def LeyRestoSaldo : Prop :=
  ∀ {n t : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n) (_hn : t < n) (z : Posicion n),
    (∑ i, φ i) = 0 →
      (∑ i ∈ (filasRuta π t)ᶜ, φ i) = -(n : ℝ) * saldo φ (vista π (t,z))

end
end ReinasFila
