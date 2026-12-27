import ReinasMascara.CasoMeta
namespace ReinasMascara
open ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}


/-- Función total. El resultado prueba que en los casos usados se toma la primera rama. -/
def elegida {r s : ℕ} (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r)) :=
  if h : ∃ x, esAccion a I J x then h.choose else (0 : ℝ)

def LeyEpsilon : Prop :=
  ∀ {C b c γ : ℝ}, 0 < C → 0 < b → 0 < c → 0 < γ → γ ≤ 1 →
    ∃ (ε : ℕ → ℝ) (N : ℕ), ErrorO 1 ε ∧
    ∀ n : ℕ, N ≤ n → 0 < n → 0 ≤ ε n ∧ ε n ≤ 1/2 ∧
    ∀ {m r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
      {z : Fin r → ℝ} {O : Finset (Fin r)}, r ≤ 6*n →
      Padre m n a q z O C b c γ →
      Control a q z (ε n) ∧ esAccion a univ univ (elegida a univ univ) ∧
      ∀ e, (a e).card = 4 →
        let I := (retirados a e)ᶜ
        let J := (a e)ᶜ
        let Δ := elegida a I J - elegida a univ univ
        esAccion a I J (elegida a I J) ∧ PorAtomos (ε n) (q e) Δ ∧
          |Δ - Real.log (q e)| ≤ 14*ε n

/-- Sólo identificación de los números en los extremos. La existencia de campos
de un hijo, incluido el primer hijo que sale, no se pide como premisa. -/
def Trayecto (D : Datos n) (π : OrdenFila n) (p : Pesos n) (A : ProbFila n)
    (V C b c γ : ℝ) : Prop :=
  (∀ t (h : t < n), t < D.T → ∀ z, ParcialLegal π t z → sinSalida π (D.F π) t z →
    ¬D.F π t z →
    ∃ (r s : ℕ) (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ)
      (g : Fin r → ℝ) (O : Finset (Fin r)) (j : Fin r) (e : Fin n → Fin s),
      r ≤ 6*n ∧ Padre (n-t) n a q g O C b c γ ∧
      A t z = elegida a univ univ ∧ Set.InjOn e ↑(columnas π t h z) ∧
      (columnas π t h z).image e = univ.filter (fun i => j ∈ a i) ∧
      ∀ k ∈ columnas π t h z, (a (e k)).card = 4 ∧ p t z k = q (e k) ∧
        A (t+1) (coloca π t h z k) = elegida a (retirados a (e k))ᶜ (a (e k))ᶜ) ∧
  ∀ a ∈ tramoReal π (D.F π) D.T,
    |(pot D π a - A a.1 a.2) - (D.p - A 0 (restringe π 0 a.2))| ≤ V


def Entrada (d : ∀ n, Datos n) (J : ℕ) (lam cara fuera σ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (C A c d₀ E L V M β ι γ : ℝ) (N : ℕ), ErrorO 4 η ∧
    0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d₀ ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 < M ∧ 0 < β ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ n ≥ N, 0 < n →
      Local (d n) J fuera L (η n) (C * costeLlegada 2 J n lam cara σ d₀)
        (E * (1 + (n:ℝ)^(2/3:ℝ))) ∧
      ∃ (p : OrdenFila n → Pesos n) (U : OrdenFila n → ProbFila n),
        (∀ π, Trayecto (d n) π (p π) (U π) V M β ι γ) ∧
        masaMala (d n) (fun π => leePeso π (p π)) ≤ A * Real.exp (-c*(n:ℝ))



def LeyEntrada : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ},
    Entrada d J lam cara fuera σ → Macros d J lam cara fuera σ

def LeyFinal : Prop :=
  ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → Entrada d J lam cara fuera σ →
    InicioNeto (fun n => (d n).p) P det B T J → DatosArranque det M₂ B T E L → RestosDos E L b →
    Plano (junta (estacionarios E L b) B 1) 𝔠 →
    Filter.Tendsto (junta (estacionarios E L b) B 2) Filter.atTop (nhds c₂) →
    ConcluyeDos (logPredictor P det E L b) 𝔠 c₂


end
end ReinasMascara
