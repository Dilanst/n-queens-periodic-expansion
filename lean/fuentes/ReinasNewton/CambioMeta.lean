import ReinasNewton.ControlMeta
import ReinasNewton.FirmeTasaMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}
def LeyControlFuerte : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∃ N : ℕ, 128 ≤ N ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : CorteD) (n : ℕ), N ≤ n →
      cambio b Y (k+1) n - respuesta b Y n ∈
        Set.Icc (0:ℝ) (C/(n:ℝ)^(2^(k+2):ℕ))

def cambioExacto (b : CorteD) (X : ∀ n, Tabla n) (Y : Caminos) : ℕ → ℝ :=
  toma b (fun n i => Real.exp (levanta (X n) i) - Real.exp (Y n 0 i))

def TableroD (F : Perfil) (Y : Caminos) : Prop :=
  ∀ b, ∃ c : ℕ → ℕ → ℝ, (∀ n, c 0 n = 0 ∧ c 1 n = 0) ∧
    (∀ q, Corte (respuesta b Y) c q ∧ ReinasOperador.Rama F q (respuesta b Y)) ∧
    (∀ k q : ℕ, q < 2^(k+2) → Corte (cambio b Y (k+1)) c q ∧
      ReinasOperador.Rama F q (cambio b Y (k+1))) ∧
    ∀ X : ∀ n, Tabla n, (∀ n ≥ 128, Exacta (X n)) →
      ∀ q, Corte (cambioExacto b X Y) c q ∧ ReinasOperador.Rama F q (cambioExacto b X Y)

def LeyTableroD : Prop := ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F →
  valida F Y → TableroD F Y

def LeyRealizaD : Prop :=
  ∃ (F : Perfil) (Y : Caminos) (X : ∀ n, Tabla n), Fisico F ∧ Normal F ∧
    valida F Y ∧ (∀ n ≥ 128, Exacta (X n)) ∧ TableroD F Y

end
end ReinasNewton
