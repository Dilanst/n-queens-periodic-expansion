import ReinasTrayecto.SalidaMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- u es la integral de la vacancia transversal dentro de cada tramo, l su longitud. -/
structure Particion where
  p : ℕ
  I : Finset ℕ → Fin p
  l : Fin p → ℝ
  u : Fin p → ℝ
  inf : ∀ i, 0 ≤ u i
  sup : ∀ i, u i ≤ l i
  total : (∑ i, l i) ≤ 1

def objetivo (D : Particion) (x : ℝ) (i : Fin D.p) :=
  x^2 * (D.u i + x * (D.l i - D.u i))

def fraccion (n t : ℕ) : ℝ := ((n-t:ℕ):ℝ)/n

def difLinea (D : Particion) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (j : ℕ) :=
  ∑ k, |observaOblicua (tramoD π t z j) D.I n k - objetivo D (fraccion n t) k|

def LeyObjetivo : Prop :=
  ∀ (D : Particion) {x y : ℝ}, 0 ≤ y → y ≤ x → x ≤ 1 →
    (∀ i, objetivo D x i ≤ x^2 * D.l i) ∧
    (∑ i, |objetivo D x i - objetivo D y i|) ≤ 3*(x-y)

def LeyPasoObjetivo : Prop :=
  ∀ (D : Particion) {n t : ℕ}, t < n →
    (∑ i, |objetivo D (fraccion n t) i - objetivo D (fraccion n (t+1)) i|) ≤ 3/(n:ℝ)

end
end ReinasTrayecto
