import ReinasPaso.EnlaceMetaV2
import ReinasPaso.AjusteMeta
import ReinasPaso.CasillasMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}
abbrev Pesos (n : ℕ) := ℕ → Posicion n → Fin n → ℝ

/-- Lee el padre y la columna de la última inserción en el propio hijo. -/
def leePeso (π : OrdenFila n) (p : Pesos n) : ProbFila n :=
  fun t y => if h : t < n then p t (restringe π t y) (y (π ⟨t,h⟩)) else 0

def EnCasillas (D : Datos n) (π : OrdenFila n) (p : Pesos n) (A : ProbFila n) (B K : ℝ) : Prop :=
  (∀ t (h : t < n), t < D.T → ∀ z, ParcialLegal π t z → sinSalida π (D.F π) t z →
    ¬D.F π t z →
    (∑ c ∈ columnas π t h z, p t z c) = 1 ∧
    ∀ c ∈ columnas π t h z, PorAtomos (K / (n:ℝ)) (p t z c)
      (A (t+1) (coloca π t h z c) - A t z)) ∧
  ∀ a ∈ tramoReal π (D.F π) D.T,
    |(pot D π a - A a.1 a.2) - (D.p - A 0 (restringe π 0 a.2))| ≤ B

def LeyAristaFisica : Prop :=
  ∀ {n : ℕ} {D : Datos n} {π : OrdenFila n} {p : Pesos n} {A : ProbFila n} {B K : ℝ},
    D.T ≤ n → 0 ≤ K → K / (n:ℝ) ≤ 1/2 → EnCasillas D π p A B K →
    Bethe D π (leePeso π p) A B (14*K)

def LeySumaFisica : Prop :=
  ∀ {n : ℕ} (D : Datos n) (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n),
    ParcialLegal π t z →
    enlaceHijo D π t z = ∑ c ∈ columnas π t h z, Real.exp
      (pot D π (t+1,coloca π t h z c) - pot D π (t,z))

def Insumos (d : ∀ n, Datos n) (J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (C A c d₀ E L V K : ℝ) (N : ℕ), ErrorO 4 η ∧
    0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 ≤ K ∧
    ∀ n ≥ N, 0 < n →
      Local (d n) J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ))) ∧
      ∃ (p : OrdenFila n → Pesos n) (U : OrdenFila n → ProbFila n),
        (∀ π, EnCasillas (d n) π (p π) (U π) V K) ∧
        masaMala (d n) (fun π => leePeso π (p π)) ≤ A * Real.exp (-c*(n:ℝ))

def LeyInsumos : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ},
    Insumos d J lam cara fuera σ → PorFilas d J lam cara fuera σ


def LeyTransferenciaFisica : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz},
    Suficiente 2 J lam cara fuera σ → Insumos d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    TransferidaDos (logPredictor P det E L b) (junta (estacionarios E L b) B)

def LeyLimiteFisico : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → Insumos d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (junta (estacionarios E L b) B 1) 𝔠 →
    Filter.Tendsto (junta (estacionarios E L b) B 2) Filter.atTop (nhds c₂) →
    ConcluyeDos (logPredictor P det E L b) 𝔠 c₂


end
end ReinasPaso
