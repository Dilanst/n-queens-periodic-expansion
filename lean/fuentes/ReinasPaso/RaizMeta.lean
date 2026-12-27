import ReinasPaso.Base

namespace ReinasPaso
open ReinasOperador ReinasEstabilidad ReinasEnergia ReinasExistencia ReinasAnaliticas
noncomputable section

/-- La identidad del potencial y las torres se comprueban en una sola profundidad. -/
def InicioHasta (p P det : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J : ℕ) : Prop :=
  ∃ m : ℕ, ∀ n ≥ m, 0 < n →
    p n = inicial P det B T J n ∧
    ∀ i < J, T (i+1) n = coefStirling (i+1) / (n:ℝ)^(i+1)

/-- Sólo se acotan las filas descartadas. Cada una admite un umbral propio. -/
def ExtrasRaiz (J : ℕ) (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 3 ≤ i → i ≤ J → ErrorO 0 (fun n => (n:ℝ)^i * B i n)

/-- Para las filas descartadas incluso basta controlar la diferencia sin normalizar. -/
def LeyRecorteInicial : Prop :=
  ∀ {P det : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ}, 2 ≤ J →
    (∀ i : ℕ, 3 ≤ i → i ≤ J → ErrorO 3 (fun n => B i n - T i n)) →
    ErrorO 3 (fun n => inicial P det B T J n - inicial P det B T 2 n)

/-- La versión corta sólo identifica las dos primeras torres positivas. -/
def LeyRaizDosCorta : Prop :=
  ∀ {p P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ} {E L b : CampoRaiz}, 2 ≤ J →
    (∃ m : ℕ, ∀ n ≥ m, 0 < n →
      p n = inicial P det B T J n ∧
      ∀ i < 2, T (i+1) n = coefStirling (i+1) / (n:ℝ)^(i+1)) →
    DatosArranque det M₂ B T E L → RadioUniforme E → RadioUniforme L → RadioUniforme b →
    (∀ i : ℕ, 3 ≤ i → i ≤ J → ErrorO 3 (fun n => B i n - T i n)) →
    RaizDos p (logPredictor P det E L b) (junta (estacionarios E L b) B)

def LeyRaizDos : Prop :=
  ∀ {p P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ} {E L b : CampoRaiz}, 2 ≤ J →
    InicioHasta p P det B T J →
    DatosArranque det M₂ B T E L → RadioUniforme E → RadioUniforme L → RadioUniforme b →
    ExtrasRaiz J B →
    RaizDos p (logPredictor P det E L b) (junta (estacionarios E L b) B)

end
end ReinasPaso
