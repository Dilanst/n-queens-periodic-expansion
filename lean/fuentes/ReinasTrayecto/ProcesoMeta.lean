import ReinasTrayecto.BordeMeta
import ReinasTrayecto.TestigoMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- No se decide el estado de un hijo por el futuro de la permutación. -/
structure Proceso (n : ℕ) where
  desvio : OrdenFila n → ℕ → Posicion n → ℝ
  potencial : OrdenFila n → ℕ → Posicion n → ℝ
  origen : ℝ
  masas : OrdenFila n → Campos n

def para (X : Proceso n) (b ρ : ℝ) : Datos n where
  T := parada b n
  F := fun π t z => ρ ≤ X.desvio π t z
  P := X.potencial
  p := X.origen
  H := fun π z => X.desvio π (parada b n) z < ρ

def rutaPeso (X : Proceso n) (π : OrdenFila n) := leePeso π (elige π (X.masas π))

structure Zona (X : Proceso n) (J : ℕ) (b ρ C c γ U : ℝ) : Prop where
  inicio : ∀ π z, ParcialLegal π 0 z → X.desvio π 0 z < ρ
  salto : ∀ π t, t+1 ≤ parada b n → ∀ z, ParcialLegal π (t+1) z →
    X.desvio π (t+1) z ≤ X.desvio π t (restringe π t z) + ρ
  interior : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    X.desvio π t z < 2*ρ →
    Perfil π t z (X.masas π t z) C c γ ∧
      Formula J n (n-t) (vivas π t z) U (pot (para X b ρ) π (t,z) - accion π t z)

def LeyZona : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
    ∀ π, reconstruye (para X b ρ) π (X.masas π) C c γ ∧
      Fronteras (para X b ρ) π J C c γ U

def LeyParadaReal : Prop :=
  ∀ {C b c γ U : ℝ} {J : ℕ}, 0 < C → 0 < b → b < 1 → 0 < c → 0 < γ → γ ≤ 1 →
    ∃ (N : ℕ) (V : ℝ), ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ {X : Proceso n} {ρ A d : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
      Testigo (para X b ρ) (rutaPeso X) A d →
      (∀ π, Trayecto (para X b ρ) π (elige π (X.masas π)) (accion π) V C b c γ) ∧
      masaMala (para X b ρ) (rutaPeso X) ≤ A * Real.exp (-d*(n:ℝ))

end
end ReinasTrayecto
