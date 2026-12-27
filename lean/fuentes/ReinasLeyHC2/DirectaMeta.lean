import ReinasDiscrepancia

namespace ReinasLeyHC2
open ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

variable {n : ℕ}

/-- Parte determinista de PasoTC. El precio de la salida se da aparte,
con la misma parada, sin pedir un testigo exponencial intermedio. -/
structure PasoFijo (D : DatosTC n) (X : Proceso n) (b ρ α C c γ U : ℝ) (J : ℕ) (fuera L η δ B : ℝ) : Prop where
  medida : X.desvio = totalTC D
  inicio : ∃ π z, totalTC D π 0 z < ρ
  interior : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    X.desvio π t z < 2*ρ →
    ReconstruyeTC D π t z (X.masas π t z) C c γ ∧
      Formula J n (n-t) (vivas π t z) U (pot (para X b ρ) π (t,z) - accion π t z)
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
def BaseTC (X : ∀ n, Proceso n) (J : ℕ) (b ρ lam cara fuera σ : ℝ) : Prop :=
  0 < b ∧ b < 1 ∧ 0 < ρ ∧
  ∃ (η : ℕ → ℝ) (C d₀ E L M ι γ α U : ℝ) (N : ℕ),
    ErrorO 4 η ∧ 0 ≤ C ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧
    0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧ b + ρ/b < α ∧
    ∀ n ≥ N, 0 < n →
      ∃ D : DatosTC n, PasoFijo D (X n) b ρ α M ι γ U J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ)))

/-- La constante A y el exponente d son fijos antes de elegir n. -/
def ColaDirecta (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A d : ℝ) (N : ℕ), 0 ≤ A ∧ 0 < d ∧ ∀ n ≥ N, 0 < n →
    masaMala (para (X n) b ρ) (rutaPeso (X n)) ≤ A * Real.exp (-d*(n:ℝ))

/-- La cota de salto de totalTC ya contiene el coste de la oblicua. -/
def LeyZonaFija : Prop :=
  ∀ {n J : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ α C c γ U fuera L η δ B : ℝ},
    PasoFijo D X b ρ α C c γ U J fuera L η δ B → 394/(n:ℝ) ≤ ρ →
    Zona X J b ρ C c γ U

/-- Compatibilidad con los dos criterios anteriores para la deriva. -/
def LeyDesdeMomentos : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {b ρ lam cara fuera σ : ℝ},
    RealizaTC X J b ρ lam cara fuera σ →
    BaseTC X J b ρ lam cara fuera σ ∧ ColaDirecta X b ρ

def LeyIngresoDirecto : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {b ρ lam cara fuera σ : ℝ},
    BaseTC X J b ρ lam cara fuera σ → ColaDirecta X b ρ →
    ReinasMascara.Entrada (fun n => para (X n) b ρ) J lam cara fuera σ

def LeyCierreDirecto : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → ColaDirecta X a ρ →
    InicioNeto (fun n => (X n).origen) P det B T J → InicioTC det M₂ B T E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
        junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂))

end
end ReinasLeyHC2
