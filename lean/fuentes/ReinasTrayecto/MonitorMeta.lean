import ReinasTrayecto.ObjetivoMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- Para cada prefijo se separa la contribución común de la parte de máximos.
El segundo término incluye las otras líneas y las observaciones congeladas.
La cota superior que se les pide es contra el máximo anterior completo. -/
structure Monitor (X : Proceso n) (b K : ℝ) where
  D : ℕ → Particion
  comun : OrdenFila n → ℕ → Posicion n → ℝ
  otras : OrdenFila n → ℕ → Posicion n → ℝ
  positiva : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z → 0 ≤ comun π t z
  maximo : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z → ∀ r,
    X.desvio π t z ≤ r ↔ otras π t z ≤ r ∧
      ∀ j ∈ vivas π t z, 2*n ≤ j → comun π t z + difLinea (D j) π t z j ≤ r
  avance : ∀ π t, t+1 ≤ parada b n → ∀ z, ParcialLegal π (t+1) z →
    comun π (t+1) z ≤ comun π t (restringe π t z) + K/(n:ℝ) ∧
    otras π (t+1) z ≤ X.desvio π t (restringe π t z) + K/(n:ℝ)

def LeyPasoLinea : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ} (D : Particion),
    t < n → ParcialLegal π (t+1) z → 2*n ≤ j → j ∈ vivas π (t+1) z →
    j ∈ vivas π t (restringe π t z) ∧
      difLinea D π (t+1) z j ≤ difLinea D π t (restringe π t z) j + 6/(n:ℝ)

def LeyPasoMonitor : Prop :=
  ∀ {n : ℕ} {X : Proceso n} {b K : ℝ}, Monitor X b K →
    ∀ π t, t+1 ≤ parada b n → ∀ z, ParcialLegal π (t+1) z →
    X.desvio π (t+1) z ≤ X.desvio π t (restringe π t z) + (K+6)/(n:ℝ)

def LeyLectura : Prop :=
  ∀ {n : ℕ} {X : Proceso n} {b K ρ : ℝ}, 0 < n → Monitor X b K →
    ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    X.desvio π t z < ρ → Observa π t z ρ

end
end ReinasTrayecto
