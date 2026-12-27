import ReinasPuente.Origen
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

structure RegularEnRaiz (n : ℕ) : Prop where
  suave : ∀ a : Ind n (raiz n), ContDiffAt ℝ 2 (fun t => familiaRaiz n t a) 0
  punto : ∀ᶠ t : ℝ in 𝓝 0, EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)

def LeyDerivadaTres : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {q : ℝ → ℝ} {v : ℝ}, HasDerivAt q v 0 →
    HasDerivAt (fun t => tresLineas n t (q t)) (-3*v + (3/2)*(n:ℝ)*(q 0)^2) 0

def LeyDerivadaE : Prop :=
  LeyDerivadaTres → ∀ {n : ℕ}, 0 < n → RegularEnRaiz n →
    HasDerivAt (entropiaEscala n) ((3/2)*(n:ℝ)*M₂fis n) 0

def LeyDerivadaD : Prop :=
  ∀ {n : ℕ}, 0 < n → RegularEnRaiz n →
    HasDerivAt (diagEscala n) (12 * (n:ℝ) * M₂fis n) 0

def LeyLocal : Prop :=
  ∀ {n : ℕ}, 0 < n → RegularEnRaiz n →
    Lfis.coef 1 n = 0 ∧ Lfis.coef 2 n = 3*M₂fis n

def Suavidad : Prop := ∀ᶠ n : ℕ in atTop, RegularEnRaiz n

def LeyOrigenSuave : Prop := Suavidad → LeyCoefOrigen
end
end ReinasPuente
