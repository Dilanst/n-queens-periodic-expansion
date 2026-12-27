import ConstantesDeLaColaRegular
import ColaDeInnovacionesConDependenciaDelPaso
import InnovacionesDetenidasEnLasHistoriasDeG
import MasaAgregadaEnElSoporteDeLasHistorias
import PrimeraSalidaPorInnovaciones

namespace ReinasLeyHC2
open ArticuloA ArticuloA.RealFinita ArticuloA.Historias ArticuloA.Trayectoria
open ArticuloA.Trayectoria.ProfileKernel ArticuloA.Trayectoria.Adjunto
open scoped NNReal BigOperators
noncomputable section
open Classical

/-- Cada coordenada usa su propia observable. El predicado activo se mira en el
estado que precede al salto. Se incluye el salto que provoca la salida. -/
def ruidoHC {X ι : Type} (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (Y : ι → ℕ → X → X → ℝ) (l : List X) (i : ι) (t : ℕ) : ℝ :=
  sumarPasos (innovacionActiva P ok (Y i)) 0 x 0 (l.take t)

/-- Sólo se exige seguir una ruta mala hasta su salida s, incluso si s=T.
E es la magnitud normalizada controlada por las coordenadas, D la deriva y
w la escala que convierte el ruido en unidades de E. -/
def SigueHC {X ι : Type} (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (Y : ι → ℕ → X → X → ℝ) (bad : List X → Prop)
    (T : ℕ) (L u w : ℝ) : Prop :=
  ∀ atom ∈ rutas P 0 T x, bad atom.2 →
    ∃ (s : ℕ) (E : ℕ → ℝ) (D : ι → ℕ → ℝ), s ≤ T ∧ u ≤ E s ∧
      (∀ i t, t < s → |D i t| ≤ L * (E t + 1)) ∧
      (∀ t ≤ s, ∃ i, E t ≤
        |w * ruidoHC P x ok Y atom.2 i t + ∑ j ∈ Finset.range t, D i j|)

/-- El soporte sin repeticiones permite usar masa_de_salida aun si hay varios
átomos que representan la misma historia. -/
def LeyPesoEvento : Prop :=
  ∀ {X : Type} (l : Atoms ℝ≥0 X) (b : X → Prop),
    (∑ x ∈ (l.map Prod.snd).toFinset, if b x then masaAgregada l x else 0) =
      (avg masas l (mark masas b)).val

/-- Adaptador de las dos colas del artículo 2 para un núcleo arbitrario. -/
def LeyBilateral : Prop :=
  ∀ {X : Type} (P : ℕ → X → Atoms ℝ≥0 X) (law : ∀ t x, total masas (P t x) = 1)
    (D : ℕ → X → X → ℝ) {B θ : ℝ},
    (∀ t x, media (P t x) (D t x) = 0) →
    (∀ t x, ∀ j ∈ P t x, |D t x j.2| ≤ B) →
    0 ≤ θ → θ * B ≤ 1 →
    ∀ (m T : ℕ), m ≤ T → ∀ (x : X) (g : ℝ),
      (avg masas (rutas P 0 T x)
        (mark masas (fun l => g < |sumarPasos D 0 x 0 (l.take m)|))).val ≤
      2 * Real.exp ((m : ℝ) * (θ * B)^2 - θ * g)

/-- Concentración a horizonte finito, con la escala w y el margen explícitos. -/
def LeySalidaHC : Prop :=
  ∀ {X ι : Type} [Fintype ι] (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
    (ok : ℕ → X → Prop) (Y : ι → ℕ → X → X → ℝ) (bad : List X → Prop)
    (T : ℕ) {B θ g L u w : ℝ},
    (∀ t z, total masas (P t z) = 1) →
    (∀ i t z, ok t z → ∀ j ∈ P t z, |Y i t z j.2 - media (P t z) (Y i t z)| ≤ B) →
    0 ≤ B → 0 ≤ θ → θ * B ≤ 1 → 0 ≤ g → 0 ≤ L → 0 < w →
    (w * g + 1) * Real.exp (T * L) < u → SigueHC P x ok Y bad T L u w →
    (avg masas (rutas P 0 T x) (mark masas bad)).val ≤
      (Fintype.card ι : ℝ) * (T + 1) * (2 * Real.exp (T * (θ * B)^2 - θ * g))

/-- Se eligen c y N antes del tamaño, la ley, la máscara y las coordenadas.
Se admite un factor fijo K en el número de coordenadas. -/
def LeyColaUniforme : Prop :=
  ∀ {A B α u K : ℝ}, 0 ≤ A → 0 < B → 0 < α → 2 * Real.exp (2 * A) < u → 0 ≤ K →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ T ≤ 2 * n,
      ∀ {X ι : Type} [Fintype ι] (P : ℕ → X → Atoms ℝ≥0 X) (x : X)
        (ok : ℕ → X → Prop) (Y : ι → ℕ → X → X → ℝ) (bad : List X → Prop),
        (Fintype.card ι : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) →
        (∀ t z, total masas (P t z) = 1) →
        (∀ i t z, ok t z → ∀ j ∈ P t z, |Y i t z j.2 - media (P t z) (Y i t z)| ≤ B) →
        SigueHC P x ok Y bad T (A / n) u (1 / (α * n)) →
        (avg masas (rutas P 0 T x) (mark masas bad)).val ≤ K * Real.exp (-(c * n))

end
end ReinasLeyHC2
