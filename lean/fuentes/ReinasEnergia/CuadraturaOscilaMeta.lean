import ReinasL2
import ReinasOperador

namespace ReinasEnergia
open ReinasOperador ReinasGanancia ReinasTaylor ReinasL2 MeasureTheory Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000


/-- Un control de oscilación en cada hoja salvo en los cortes dados. -/
def OscilaHoja (F : Linea → ℝ) (B : ℝ) (c : Fin 6 → Finset ℝ) (η : ℝ → ℝ) : Prop :=
  Integrable F tab ∧ (∀ x, |F x| ≤ B) ∧ (∀ j, (c j).card ≤ 4) ∧
    ∀ (j : Fin 6) (a b s t h : ℝ), a ≤ b → b - a ≤ 2*h → 0 < h →
      (∀ z ∈ c j, z ∉ Icc a b) →
      s ∈ Icc a b → t ∈ Icc a b → Dom j s → Dom j t →
      |F (j,t) - F (j,s)| ≤ η h

def LeyOscilaHoja : Prop :=
  ∀ {F B c η}, OscilaHoja F B c η → (∀ h, 0 < h → 0 ≤ η h) →
    ∀ (n : ℕ) (hn : 0 < n), let h := 1 / (n:ℝ)
    |h * (∑ i : Etiqueta n hn, F (lineaFis i)) - ∫ x, F x ∂tab| ≤
      6 * η h + 100 * B * h

end
end ReinasEnergia
