import ReinasOperador.EnunciadosHojas
import ReinasOperador.EnunciadosBanda

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

def PorDominio (c : Fin 6 → Finset ℝ) (F : Fin 6 → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ j : Fin 6, ∀ a b : ℝ, a ≤ b → (∀ z ∈ Icc a b, Dom j z) →
    (∀ t ∈ c j, t ∉ Icc a b) → Lip a b L (F j)

def LeyDomCelda : Prop :=
  ∀ {n : ℕ} {hn : 0 < n} (i : Etiqueta n hn) {x : ℝ},
    x ∈ Icc (izFis i) (deFis i) → Dom (hojaFis i) x

def LeyNormalizaCelda : Prop :=
  ∀ {f : ℝ → ℝ} {a b z h L u : ℝ}, a < b → b-a ≤ 2*h → z ∈ Icc a b →
    0 ≤ L → Lip a b L f → Media f a b u →
    ∃ (g : ℝ → ℝ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ f z = g t ∧
      Integral g u ∧ Lip 0 1 (2*h*L) g

def LeyCeldasDominio : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) {F : Fin 6 → ℝ → ℝ} {q B L : ℝ} {c : Fin 6 → Finset ℝ},
    (∀ j, (c j).card ≤ 4) → PorDominio c F L → (∀ j x, |F j x| ≤ B) →
    0 ≤ L → IntegracionHojas n F q →
    CeldasInv (fun i : Etiqueta n hn => F (hojaFis i) (nodoFis i)) q (1/(n:ℝ)) L B 50

end ReinasOperador
