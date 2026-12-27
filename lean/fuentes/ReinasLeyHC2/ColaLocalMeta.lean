import ReinasLeyHC2.ColaMeta
import TelescopadoHastaElPrimerIndiceDeSalida

namespace ReinasLeyHC2
open ArticuloA ArticuloA.RealFinita ArticuloA.Historias ArticuloA.Trayectoria
open ArticuloA.Trayectoria.ProfileKernel ArticuloA.Trayectoria.Adjunto
open scoped NNReal BigOperators
noncomputable section
open Classical

/-- Las coordenadas F son discrepancias firmadas en unidades del radio.
Se aplica la cota de los saltos a n veces el incremento. -/
def saltoHC {X ι : Type} (n : ℕ) (F : ι → ℕ → X → ℝ)
    (i : ι) (t : ℕ) (z y : X) : ℝ :=
  n * (F i (t + 1) y - F i t z)

/-- Sólo se pide la deriva en los padres transmitidos antes de la salida.
En el último estado basta una coordenada que detecte el radio. -/
def LocalHC {X ι : Type} (n : ℕ) (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (F : ι → ℕ → X → ℝ) (bad : List X → Prop)
    (T : ℕ) (A α ρ : ℝ) : Prop :=
  (∀ i, |F i 0 x| ≤ α) ∧
    ∀ a ∈ rutas P 0 T x, bad a.2 →
      let z := estadoTrasPrefijo x a.2
      ∃ (s : ℕ) (Δ : ℕ → ℝ), s ≤ T ∧ ρ ≤ Δ s ∧
        (∀ t < s, ok t (z t)) ∧
        (∀ i t, t < s → |media (P t (z t)) (saltoHC n F i t (z t))| ≤ A * Δ t) ∧
        (∀ t ≤ s, ∃ i, Δ t ≤ |F i t (z t)|)

def LeyTelescopioHC : Prop :=
  ∀ {X ι : Type} (n : ℕ) (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (F : ι → ℕ → X → ℝ) (l : List X) (i : ι) (t : ℕ),
    let z := estadoTrasPrefijo x l
    t ≤ l.length → (∀ j < t, ok j (z j)) →
    ruidoHC P x ok (saltoHC n F) l i t +
      (∑ j ∈ Finset.range t, media (P j (z j)) (saltoHC n F i j (z j))) =
      n * (F i t (z t) - F i 0 x)

def LeySigueLocal : Prop :=
  ∀ {X ι : Type} {n : ℕ} (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (F : ι → ℕ → X → ℝ) (bad : List X → Prop)
    (T : ℕ) {A α ρ : ℝ},
    0 < n → 0 < α → LocalHC n P x ok F bad T A α ρ →
    SigueHC P x ok (saltoHC n F) bad T (A / n) (ρ / α - 1) (1 / (α * n))

/-- El radio de arranque α, aun multiplicado por exp(2A), consume a lo
sumo un cuarto del radio de salida ρ. Los parámetros se fijan antes de n. -/
def LeyColaLocal : Prop :=
  ∀ {A B α ρ K : ℝ}, 0 ≤ A → 0 < B → 0 < α → α * Real.exp (2 * A) ≤ ρ / 4 → 0 ≤ K →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ T ≤ 2 * n,
      ∀ {X ι : Type} [Fintype ι] (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
        (ok : ℕ → X → Prop) (F : ι → ℕ → X → ℝ) (bad : List X → Prop),
        (Fintype.card ι : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) →
        (∀ t z, total masas (P t z) = 1) →
        (∀ i t z, ok t z → ∀ j ∈ P t z,
          |saltoHC n F i t z j.2 - media (P t z) (saltoHC n F i t z)| ≤ B) →
        LocalHC n P x ok F bad T A α ρ →
        (avg masas (rutas P 0 T x) (mark masas bad)).val ≤ K * Real.exp (-(c * n))

end
end ReinasLeyHC2
