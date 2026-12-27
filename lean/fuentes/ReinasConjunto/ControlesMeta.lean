import ReinasCoste.FilasMeta
import ReinasCoste.GrafosMeta
import ReinasCoste.PuenteMeta
import ReinasComparacion.Base
import ReinasFila.OrigenMeta
import ReinasEstabilidad.PeriodosMeta
import ReinasPaso.EnlaceMetaV2

/-!
# Enunciados: controles conjuntos de lazos y de la parte del predictor

Cada enunciado une una ley de lazos con la forma exacta que pide la parte del predictor,
en una compilación que importa las dos bibliotecas. `ReinasCoste` sigue sin importar `SoporteL2`; sólo este
módulo de controles lo hace, a través de la parte del predictor.

* K1. La ley de coste cero de la parte del predictor con los tableros de lazos y F := B.
* K2. Los coeficientes estacionarios de las dos partes son la misma expresión.
* K3. La ley de coeficientes del predictor con el puente de cor:second: c₁ = 𝔠 y c₂ como límite.
* K4. L4 de lazos da la entrada τ de la ley de coeficientes del predictor para todo j ≥ 1.
* K5. La entrada de c₂ que pide `LeyC2Partes`, con las B de lazos en las tablas físicas: τ₂ y τ₃ sólo
  dependen de las tablas.
-/

namespace ReinasConjunto
open Filter Topology
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas ReinasPaso
noncomputable section

/-- Las B de lazos en las tablas físicas, con la forma de índices del predictor: j primero, n después. -/
def bLazos (P : ∀ n, Fin n → Fin n → ℝ) (j n : ℕ) : ℝ :=
  ReinasCoste.B j (ReinasCoste.tableroFis n (P n))

/-- K1. -/
def LeyCosteUniversalLazos : Prop :=
  ReinasFila.CosteUniversalFila (fun T : ReinasCoste.Tablero => T.n) (fun T => T.x) ReinasCoste.B

/-- K2. -/
def LeyEstacionarios : Prop :=
  ∀ (J L b : CampoRaiz) (j n : ℕ), estacionarios J L b j n =
    ReinasComparacion.estacionario (fun k => J.coef k n) (fun k => L.coef k n) (fun k => b.coef k n) j

/-- K3. Con las hipótesis de la ley de coeficientes del predictor y n R → 𝔠: d₀ + τ₂ = 𝔠, y
n²(R − 𝔠/n) → d₁ + τ₃. -/
def LeyCoeficientesC2 : Prop :=
  ∀ (F : Perfil) (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz),
    Fisico F → PaquetesDeFila D →
    (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (D k n).p = inicial P det B T k n ∧
      ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    DatosArranque det M₂ B T J L → SumaAcotada J → SumaAcotada L → SumaAcotada b →
    (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, ReinasOperador.Rama F p (junta (estacionarios J L b) B j)) →
    ∀ d τ : ℕ → ℝ,
      (∀ j, 1 ≤ j → j ≤ 2 → Plano (estacionarios J L b j) (d (j-1))) →
      (∀ j, 1 ≤ j → j ≤ 2 → Plano (fun n => (n:ℝ)^j * B j n) (τ (j+1))) →
      ∀ cerr : ℝ,
        Tendsto (fun n : ℕ => (n:ℝ) * residuoLog Q (logPredictor P det J L b) n) atTop (𝓝 cerr) →
        d 0 + τ 2 = cerr ∧
        Tendsto (fun n : ℕ => (n:ℝ)^2 * (residuoLog Q (logPredictor P det J L b) n - cerr / n)) atTop
          (𝓝 (d 1 + τ 3))

/-- K4. -/
def LeyTauLazos : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    (∀ n, 0 < n → ReinasCoste.TablaFis c K n (P n)) → ReinasCoste.MuestreaPerfil p P →
    ∃ τ : ℕ → ℝ, ∀ j : ℕ, 1 ≤ j → Plano (fun n : ℕ => (n:ℝ)^j * bLazos P j n) (τ (j+1))

/-- K5. -/
def LeyC2Conjunta : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    (∀ n, 0 < n → ReinasCoste.TablaFis c K n (P n)) → ReinasCoste.MuestreaPerfil p P →
    ∃ τ₂ τ₃ : ℝ, ∀ {d : ∀ n, Datos n} {J : ℕ} {lam cara fuera σ : ℝ} {Pr det M₂ : ℕ → ℝ}
      {T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {d₀ d₁ : ℝ},
      Suficiente 2 J lam cara fuera σ → PorFilas d J lam cara fuera σ →
      InicioNeto (fun n => (d n).p) Pr det (bLazos P) T J → DatosArranque det M₂ (bLazos P) T E L →
      RestosDos E L b → Plano (estacionarios E L b 1) d₀ →
      Tendsto (estacionarios E L b 2) atTop (𝓝 d₁) →
      ConcluyeDos (logPredictor Pr det E L b) (d₀ + τ₂) (d₁ + τ₃)

end
end ReinasConjunto
