import ReinasLimites.Base
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Un mismo precio para una malla de centros y para los dos pasos de desplazamiento. -/
def costeU (B : ℝ) := 40*|B| + 8*B^2

def LeyCentroU : Prop :=
  ∀ {B : ℝ} {f : ℝ → ℝ}, tramo B f →
    ∃ t, Area 0 1 f t ∧ ∀ n : ℕ, 0 < n → |centroS f n - t| ≤ costeU B / (n:ℝ)^2

def LeyPartidaU : Prop :=
  ∀ {l : ℕ} {B : ℝ} {f : ℝ → ℝ}, (l = 1 ∨ l = 2) → tramo B f → f 1 = 0 →
    ∃ t : ℝ, ∀ n : ℕ, 0 < n → |partida l f n - t| ≤ costeU B / (n:ℝ)^2

def LeyAmbasU : Prop :=
  ∀ {l : ℕ} {B : ℝ} {f : ℝ → ℝ}, (l = 1 ∨ l = 2) → tramo B f → f 1 = 0 →
    ∃ t : ℝ, Area 0 1 f t ∧ ∀ n : ℕ, 0 < n →
      |centroS f n - t| ≤ costeU B / (n:ℝ)^2 ∧
      |partida l f n - 2/(l:ℝ)*t| ≤ costeU B / (n:ℝ)^2

end
end ReinasLimites
