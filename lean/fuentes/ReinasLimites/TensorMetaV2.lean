import ReinasLimites.UnivarMeta
import ReinasLimites.TramosMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


def Celdas (f : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :=
  centroS (fun z => cuadradoS (f z) n) n

def EnPasos (l : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ h : Fin n, if l*h.val < n then
    let z := ((l*h.val : ℕ) : ℝ) / n
    (if h.val = 0 then (1:ℝ) else 2) * ((1-z)^2 * cuadradoS (f z) (n-l*h.val))
      else 0) / n

def LeyCerca : Prop :=
  ∀ {A : ℝ} {f : ℕ → ℝ}, 0 ≤ A →
    (∀ n m : ℕ, 0 < n → 0 < m →
      |f n - f m| ≤ A * (1/(n:ℝ)^2 + 1/(m:ℝ)^2)) →
    (∃ t, ∀ n : ℕ, 0 < n → |f n - t| ≤ A / (n:ℝ)^2) ∧ plano2 f

def LeyTensor : Prop :=
  ∀ {B : ℝ} {f : ℝ → ℝ → ℝ → ℝ}, 0 ≤ B → cubo B f →
    plano2 (Celdas f) ∧ ∀ l : ℕ, l = 1 ∨ l = 2 → plano2 (EnPasos l f)

def LeyTransporte : Prop :=
  ∀ {l : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {F : ℕ → ℕ → ℕ → ℕ → ℝ},
    (∀ n h : ℕ, l*h < n → ∀ a x : Fin (n-l*h),
      F n h a.val x.val = f (((l*h:ℕ):ℝ)/n) (medio a) (medio x)) →
    (fun n => bloque l (F n) n) = EnPasos l f

end
end ReinasLimites
