import ReinasPaso.RaizMeta

namespace ReinasPaso
open ReinasOperador ReinasEstabilidad ReinasEnergia ReinasExistencia ReinasAnaliticas
noncomputable section

/-- Sólo importan las tres evaluaciones en la malla. En particular no se
suponen convergencia de la serie ni cotas de coeficientes superiores. -/
def RestosDos (E L b : CampoRaiz) : Prop :=
  ErrorO 4 (RestoCampo E 3) ∧ ErrorO 5 (RestoCampo L 4) ∧ ErrorO 3 (RestoCampo b 2)

def InicioNeto (p P det : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J : ℕ) : Prop :=
  (∃ m : ℕ, ∀ n ≥ m, 0 < n →
    p n = inicial P det B T J n ∧
    ∀ i < 2, T (i+1) n = coefStirling (i+1) / (n:ℝ)^(i+1)) ∧
  ∀ i : ℕ, 3 ≤ i → i ≤ J → ErrorO 3 (fun n => B i n - T i n)

def LeyInicioNeto : Prop :=
  ∀ {p P det : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ}, 2 ≤ J →
    InicioHasta p P det B T J → ExtrasRaiz J B → InicioNeto p P det B T J

def LeyOrigenFinito : Prop :=
  ∀ {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz},
    IdentidadesOrigen det M₂ B T E L → RestosDos E L b →
    ErrorO 3 (fun n => principal P det principalExacto B T n - logPredictor P det E L b n -
      parcial (estacionarios E L b) 2 n)

def LeyRaizDesdeOrigen : Prop :=
  ∀ {p P det : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ} {E L b : CampoRaiz}, 2 ≤ J →
    InicioNeto p P det B T J →
    ErrorO 3 (fun n => principal P det principalExacto B T n - logPredictor P det E L b n -
      parcial (estacionarios E L b) 2 n) →
    RaizDos p (logPredictor P det E L b) (junta (estacionarios E L b) B)

def LeyRaizNeta : Prop :=
  ∀ {p P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ} {E L b : CampoRaiz}, 2 ≤ J →
    InicioNeto p P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    RaizDos p (logPredictor P det E L b) (junta (estacionarios E L b) B)

def LeyRaizFinita : Prop :=
  ∀ {p P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J : ℕ} {E L b : CampoRaiz}, 2 ≤ J →
    InicioHasta p P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    ExtrasRaiz J B →
    RaizDos p (logPredictor P det E L b) (junta (estacionarios E L b) B)

end
end ReinasPaso
