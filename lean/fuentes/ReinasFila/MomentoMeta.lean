import ReinasFila.LocalMeta
import ReinasFila.SaldoMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- Ley completa del incremento de una suma sobre filas, con los pesos
originales de las columnas y sin condicionar a una permutación futura. -/
def LeyMomentoFila : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (π : OrdenFila n) (z : Posicion n),
    totalTC D π t z < ρ → llegaHC (tablero X b ρ) t (vista π (t,z)) →
    ∀ (φ : Fin n → ℝ) (g : ℝ → ℝ),
      let v := vista π (t,z)
      ArticuloA.RealFinita.media (nucleo (tablero X b ρ) t v)
        (fun y => g (cambio (saldo φ) v y)) =
        (∑ r ∈ (filasRuta π t)ᶜ, g (φ r)) / ((n-t : ℕ) : ℝ)

def LeyDerivaSaldo : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (π : OrdenFila n) (z : Posicion n),
    totalTC D π t z < ρ → llegaHC (tablero X b ρ) t (vista π (t,z)) →
    ∀ φ : Fin n → ℝ, (∑ i, φ i) = 0 →
      let v := vista π (t,z)
      ArticuloA.RealFinita.media (nucleo (tablero X b ρ) t v) (cambio (saldo φ) v) =
        -(n:ℝ) * saldo φ v / ((n-t : ℕ) : ℝ)

def LeyCotaSaldo : Prop :=
  ∀ {n J t : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → Previsible X → 0 < b → 0 < ρ → Zona X J b ρ C c γ U →
    t < parada b n → ∀ (π : OrdenFila n) (z : Posicion n),
    totalTC D π t z < ρ → llegaHC (tablero X b ρ) t (vista π (t,z)) →
    ∀ φ : Fin n → ℝ, (∑ i, φ i) = 0 →
      let v := vista π (t,z)
      |ArticuloA.RealFinita.media (nucleo (tablero X b ρ) t v) (cambio (saldo φ) v)| ≤
        (1/b) * |saldo φ v|
end
end ReinasFila
