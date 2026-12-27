import ReinasFila.Saldo
import ReinasFila.Base
import ReinasFila.LocalMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n t : ℕ}

def leidas (v : Vista n) := univ.filter (fun i : Fin n => ∃ j, v.2 j = some i)

def saldoCol (φ : Fin n → ℝ) (v : Vista n) : ℝ :=
  (∑ k ∈ (leidas v).image v.1.2, φ k) / n

def LeyLeidasVista : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (a : Historia n), leidas (vista π a) = filasRuta π a.1

def LeyLeidasInserta : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n), t < n → ∀ (z : Posicion n) (r k : Fin n),
    leidas (inserta π t z r k) = insert r (filasRuta π t)

def LeySaldoColVista : Prop :=
  ∀ {n : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n) (a : Historia n),
    saldoCol φ (vista π a) = (∑ i ∈ (filasRuta π a.1).image a.2, φ i) / n

def LeyRestoSaldoCol : Prop :=
  ∀ {n t : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n), t < n → ∀ z : Posicion n,
    (∑ i, φ i) = 0 →
      (∑ i ∈ ((filasRuta π t).image z)ᶜ, φ i) = -(n : ℝ) * saldoCol φ (vista π (t,z))

def LeyCambioSaldoCol : Prop :=
  ∀ {n t : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n), t < n → ∀ (z : Posicion n) (r k : Fin n),
    r ∈ (filasRuta π t)ᶜ → k ∈ columnasDe π t z r →
      cambio (saldoCol φ) (vista π (t,z)) (inserta π t z r k) = φ k

def LeyCambioSaldo : Prop :=
  ∀ {n t : ℕ} (φ : Fin n → ℝ) (π : OrdenFila n), t < n → ∀ (z : Posicion n) (r k : Fin n),
    r ∈ (filasRuta π t)ᶜ →
      cambio (saldo φ) (vista π (t,z)) (inserta π t z r k) = φ r

end
end ReinasFila
