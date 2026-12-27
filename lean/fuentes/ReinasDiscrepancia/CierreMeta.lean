import ReinasDiscrepancia.CongelaIIMeta
import ReinasDiscrepancia.HistoriaMeta
import ReinasDiscrepancia.FibrasMeta
import ReinasDiscrepancia.SignosMeta
import ReinasDiscrepancia.BrechaMeta
import ReinasDiscrepancia.UnidoMeta
import ReinasDiscrepancia.OrigenMeta

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n t : ℕ}

/-- Prueba por comparación con una matriz de referencia. e recoge la excepción
geométrica. δ es el coste por patrón al congelar los pesos en cada caja. -/
def PorPatrones (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (P : Fin (n-t) → Fin (n-t) → ℝ) (γ : ℝ) : Prop :=
  ∃ (V E : Fin (n-t) → Fin (n-t) → ℝ) (valor : Patron → ℝ)
    (centro w δ e r g : ℝ),
    P = (fun i j => V i j + E i j) ∧ segunda V g ∧ γ = g-r ∧ 0 ≤ r ∧ g ≤ 1 ∧
    |cuatroTraza E - ∑ T, signo T * valor T| ≤ e ∧
    (∀ T, |valor T - centro| ≤ w * parcela D π t z T + δ) ∧
    0 ≤ w ∧ e + w * comun D π t z + 16 * δ ≤ r^4

structure ReconstruyeTC (D : DatosTC n) (π : OrdenFila n) (t : ℕ)
    (z : Posicion n) (q : ReinasTrayecto.Peso) (C c γ : ℝ) : Prop where
  pos : ∀ S ∈ atomos n (vivas π t z), 0 < q S
  eq : ∀ j ∈ vivas π t z, ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1
  dif : ∀ i j : Fin n, cuatro i j ⊆ vivas π t z → q (cuatro i j) ≤ C/((n-t:ℕ):ℝ)
  vac : ∀ j ∈ vivas π t z, 2*n ≤ j → c ≤ q {j}
  bethe : ∃ w : ℕ → ℝ, ∀ S ∈ atomos n (vivas π t z),
    (if S.card = 4 then q S * (1 - q S)^3 else q S) = Real.exp (∑ j ∈ S, w j)
  control : ∀ R G, numerados π t z R G →
    (∃ κ, solape (axialReal (vivas π t z) q R G) κ ∧ 1 - κ ≤ (1 - γ)^2) ∨
    PorPatrones D π t z (axialReal (vivas π t z) q R G) γ

def LeyReconstruyeTC : Prop :=
  ∀ {n t : ℕ} {D : DatosTC n} {π : OrdenFila n} {z : Posicion n}
    {q : ReinasTrayecto.Peso} {C c γ : ℝ},
    ReconstruyeTC D π t z q C c γ → Perfil π t z q C c γ

structure PasoTC (D : DatosTC n) (X : Proceso n) (b ρ α C c γ U A d : ℝ) (J : ℕ) (fuera L η δ B : ℝ) : Prop where
  medida : X.desvio = totalTC D
  inicio : ∃ π z, totalTC D π 0 z < ρ
  interior : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    X.desvio π t z < 2*ρ →
    ReconstruyeTC D π t z (X.masas π t z) C c γ ∧
      Formula J n (n-t) (vivas π t z) U (pot (para X b ρ) π (t,z) - accion π t z)
  momentos : MomentosTC (para X b ρ) (rutaPeso X) A d ∨ Deriva (para X b ρ) (rutaPeso X) A d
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
def RealizaTC (X : ∀ n, Proceso n) (J : ℕ) (b ρ lam cara fuera σ : ℝ) : Prop :=
  0 < b ∧ b < 1 ∧ 0 < ρ ∧
  ∃ (η : ℕ → ℝ) (C A c d₀ E L M ι γ α U : ℝ) (N : ℕ),
    ErrorO 4 η ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧
    0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧ b + ρ/b < α ∧
    ∀ n ≥ N, 0 < n →
      ∃ D : DatosTC n, PasoTC D (X n) b ρ α M ι γ U A c J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ)))


def LeyPasoTC : Prop :=
  ∀ {n J : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ α C c γ U A d fuera L η δ B : ℝ},
    PasoTC D X b ρ α C c γ U A d J fuera L η δ B →
    Fisica X b ρ α C c γ U 394 A d J fuera L η δ B

def LeyRealizaTC : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {b ρ lam cara fuera σ : ℝ},
    RealizaTC X J b ρ lam cara fuera σ → Realizacion X J b ρ lam cara fuera σ

def LeyCierre : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → RealizaTC X J a ρ lam cara fuera σ →
    InicioNeto (fun n => (X n).origen) P det B T J → InicioTC det M₂ B T E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
        junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂))

end
end ReinasDiscrepancia
