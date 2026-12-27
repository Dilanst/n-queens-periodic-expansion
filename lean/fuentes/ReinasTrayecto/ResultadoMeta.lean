import ReinasTrayecto.DerivaMeta
import ReinasTrayecto.MonitorMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- Datos locales que aún debe proporcionar el modelo. Las condiciones de
longitud, carga, primera salida y cola exponencial no se postulan. -/
structure Fisica (X : Proceso n) (b ρ α C c γ U K A d : ℝ) (J : ℕ) (fuera L η δ B : ℝ) : Prop where
  medida : Nonempty (Monitor X b K)
  inicio : ∀ π z, ParcialLegal π 0 z → X.desvio π 0 z < ρ
  interior : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    X.desvio π t z < 2*ρ →
    Perfil π t z (X.masas π t z) C c γ ∧
      Formula J n (n-t) (vivas π t z) U (pot (para X b ρ) π (t,z) - accion π t z)
  momentos : Deriva (para X b ρ) (rutaPeso X) A d
  paso : ∀ π t (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → X.desvio π t z < ρ →
    RecorteHasta n J fuera L η
      (∑ k ∈ columnas π t h z, Real.exp
        (pot (para X b ρ) π (t+1,coloca π t h z k) - pot (para X b ρ) π (t,z)))
  llegada : ∀ π z, ParcialLegal π (parada b n) z → X.desvio π (parada b n) z < ρ →
    Corto π (parada b n) z α → Baja π (parada b n) z (X.masas π (parada b n) z) (C*α) →
    Real.exp (pot (para X b ρ) π (parada b n,z) - δ) ≤ terminan (filasRuta π (parada b n)) z ∧
    terminan (filasRuta π (parada b n)) z ≤ Real.exp (pot (para X b ρ) π (parada b n,z) + δ)
  salida : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    ρ ≤ X.desvio π t z → X.desvio π t z < 2*ρ →
    terminan (filasRuta π t) z ≤ Real.exp (pot (para X b ρ) π (t,z) + B)

/-- Umbrales fijos antes de tomar n grande, con un único corte b. -/
def Realizacion (X : ∀ n, Proceso n) (J : ℕ) (b ρ lam cara fuera σ : ℝ) : Prop :=
  0 < b ∧ b < 1 ∧ 0 < ρ ∧
  ∃ (η : ℕ → ℝ) (C A c d₀ E L M ι γ α U K : ℝ) (N : ℕ),
    ErrorO 4 η ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧
    0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧ b + ρ/b < α ∧
    ∀ n ≥ N, 0 < n →
      Fisica (X n) b ρ α M ι γ U K A c J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ)))

def LeyUmbrales : Prop :=
  ∀ {b ρ α K : ℝ}, 0 < ρ → b + ρ/b < α →
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → b + 1/(n:ℝ) + ρ/b ≤ α ∧ (K+6)/(n:ℝ) ≤ ρ

def LeyIngreso : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {b ρ lam cara fuera σ : ℝ},
    Realizacion X J b ρ lam cara fuera σ →
    Entrada (fun n => para (X n) b ρ) J lam cara fuera σ

def LeySegundo : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {a ρ lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {d₀ d₁ τ₂ τ₃ : ℝ},
    Suficiente 2 J lam cara fuera σ → Realizacion X J a ρ lam cara fuera σ →
    InicioNeto (fun n => (X n).origen) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (estacionarios E L b 1) d₀ → Plano (fun n => (n:ℝ)^1 * B 1 n) τ₂ →
    Filter.Tendsto (estacionarios E L b 2) Filter.atTop (nhds d₁) →
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 * B 2 n) Filter.atTop (nhds τ₃) →
    ConcluyeDos (logPredictor P det E L b) (d₀ + τ₂) (d₁ + τ₃)

def LeyConjunto : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → Realizacion X J a ρ lam cara fuera σ →
    InicioNeto (fun n => (X n).origen) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (junta (estacionarios E L b) B 1) 𝔠 →
    Filter.Tendsto (junta (estacionarios E L b) B 2) Filter.atTop (nhds c₂) →
    ConcluyeDos (logPredictor P det E L b) 𝔠 c₂


end
end ReinasTrayecto
