import ReinasOperador.EnunciadosHojas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ReinasOperador
open Set ReinasTaylor MeasureTheory
noncomputable section

/-- La primitiva de la integral de intervalo tiene derivada relativa en
los puntos del segmento, incluidos los dos extremos. -/
def LeyPrimitivaReal : Prop :=
  ∀ {a b L : ℝ} {f : ℝ → ℝ}, a ≤ b → IntervalIntegrable f volume a b →
    Lip a b L f → Deriva a b (fun x => ∫ t in a..x, f t) f

def LeyMediaReal : Prop :=
  ∀ {a b : ℝ} {f : ℝ → ℝ}, a < b → IntervalIntegrable f volume a b →
    Media f a b ((∫ x in a..b, f x) / (b-a))

/-- Descomposición exacta de la suma de integrales de las seis hojas,
normalizadas por sus anchuras, en medias de las 6n celdas. -/
def LeyIntegracionReal : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (F : Fin 6 → ℝ → ℝ) (q : ℝ),
    (∀ j, IntervalIntegrable (F j) volume (origenHoja j) (origenHoja j + anchoHoja j)) →
    q = (∑ j : Fin 6, (1 / anchoHoja j) *
      ∫ x in (origenHoja j)..(origenHoja j + anchoHoja j), F j x) →
    IntegracionHojas n F q

end
end ReinasOperador
