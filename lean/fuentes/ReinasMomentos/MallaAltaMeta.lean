import ReinasMomentos.Malla
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia

/-- Se permiten saltos en la pared x=y. El punto de la red que cae en ella
se paga a la izquierda. Las órdenes de Taylor pueden depender de p. -/
structure DosLadosS (f : ℝ → ℝ → ℝ) (p : ℕ) (M : ℝ) (L R : ℝ → Campos) : Prop where
  noNeg : 0 ≤ M
  iz : ∀ y ∈ Set.Ioo (0:ℝ) 1, Acotado p 0 y M (L y)
  de : ∀ y ∈ Set.Ioo (0:ℝ) 1, Acotado p y 1 M (R y)
  pesoIz : ∀ y ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ Set.Icc (0:ℝ) y, L y 1 x = f y x
  pesoDe : ∀ y ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ Set.Ioc y 1, R y 1 x = f y x

/-- Dos bordes a media celda y un contacto evaluado a una celda por ambos lados. -/
def saltoS (L R : ℝ → Campos) (w : ℕ → ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  (extremo (L y) w y 1 j - extremo (L y) w 0 (1/2) j) +
  (extremo (R y) w 1 (1/2) j - extremo (R y) w y 1 j)

def LeyAltaS : Prop :=
  ∀ {p : ℕ} {M : ℝ} {w : ℕ → ℝ} {L R : ℝ → Campos} {f : ℝ → ℝ → ℝ},
    1 ≤ p → PesosEuler p w → DosLadosS f p M L R →
    let g := fun j => centroS (saltoS L R w j)
    (∀ n : ℕ, 0 < n →
      |cuadradoS f n - sumaMalla g p n| ≤ 5*carga p w*M/(n:ℝ)^(p+1)) ∧
    ∀ P : Perfil, (∀ j ≤ p, ReinasOperador.Rama P (p-j) (g j)) →
      ReinasOperador.Rama P p (cuadradoS f)

def LeyLisaS : Prop :=
  ∀ {p : ℕ} {M : ℝ} {w : ℕ → ℝ} {L R : ℝ → Campos} {f : ℝ → ℝ → ℝ},
    1 ≤ p → PesosEuler p w → DosLadosS f p M L R →
    (∀ j ≤ p, ∃ C, Uniforme (p-j+1) 0 1 C (saltoS L R w j)) →
    (∀ P : Perfil, ReinasOperador.Rama P p (cuadradoS f)) ∧
    ∃ A, Corte (cuadradoS f) A p

end
end ReinasMomentos

