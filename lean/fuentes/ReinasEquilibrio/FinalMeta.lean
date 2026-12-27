import ReinasEquilibrio.PasoMeta
import ReinasEquilibrio.SaltosMeta
import ReinasEnergia.Variacion
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

open Filter ReinasOperador ReinasL2 ReinasAnaliticas ReinasExistencia

def LeyDiscretos : Prop :=
  ∃ (X : ∀ n : ℕ, Tabla n) (B : ℝ), 0 ≤ B ∧
    ∀ n : ℕ, 128 ≤ n → Exacta (X n) ∧ (X n).r = (X n).c ∧
      NodosPerfil n B (tablaPerfil (X n)) ∧ Margenes n (tablaPerfil (X n)) 0

def LeyFamilia : Prop :=
  ∃ (X : ∀ n : ℕ, Tabla n) (B : ℝ), AproximantesNodos (fun n => tablaPerfil (X n)) B ∧
    (∀ n : ℕ, 128 ≤ n → Exacta (X n) ∧ (X n).r = (X n).c ∧
      NodosPerfil n B (tablaPerfil (X n)) ∧ Margenes n (tablaPerfil (X n)) 0) ∧
    ∃ (U : ℕ → Perfil) (l : Filter ℕ) (P : Perfil), l.NeBot ∧ l ≤ atTop ∧
      (∀ᶠ n in l, IgualesNodos n (U n) (tablaPerfil (X n))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, CercaPerfil ε (U n) P) ∧
      ControlPerfil B P ∧ Fisico P ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, P.fila t = P.columna t

def LeyEnergiaReal : Prop :=
  ∃ (P : Perfil) (hp : Fisico P), (∀ t ∈ Set.Icc (0:ℝ) 1, P.fila t = P.columna t) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ DatosL2 P (columnas P) (operador hp) Representa δ) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → Margenes n P (B/(n:ℝ)^2)

def LeyUnica : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {x y : Tabla n}, Exacta x → Exacta y →
  x.r = x.c → y.r = y.c → x = y

def LeyCierreSinPerfil : Prop :=
  ∃ (F : Perfil) (hp : Fisico F) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
    DatosL2 F (columnas F) (operador hp) Representa δ ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, F.fila t = F.columna t) ∧
  ∀ (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz),
    PaquetesDeFila D →
    (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (D k n).p = inicial P det B T k n ∧
      ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    DatosArranque det M₂ B T J L → SumaAcotada J → SumaAcotada L → SumaAcotada b →
    (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Rama F p (junta (estacionarios J L b) B j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q (logPredictor P det J L b)) c


end
end ReinasEquilibrio
