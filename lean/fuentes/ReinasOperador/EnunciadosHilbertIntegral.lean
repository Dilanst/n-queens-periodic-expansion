import ReinasOperador.EnunciadosHilbert
import ReinasOperador.EnunciadosBanda
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set MeasureTheory
noncomputable section

/-- La medida física es la que interviene tanto en las secciones como
en el producto interior con cada representante. -/
structure Empareja {ι E : Type} [MeasurableSpace ι] [AddCommGroup E] [Module ℝ E]
    (N : Nucleo ι E) (R : (ι → ℝ) → E → Prop) (μ : Measure ι) : Prop where
  columna : ∀ x, Integrable (fun y => N.H y x) μ
  par : ∀ x f v, R f v → Integrable (fun y => N.H y x * f y) μ ∧
    N.q (N.c x) v = ∫ y, N.H y x * f y ∂μ

def LeyVariacionIntegral : Prop :=
  ∀ {ι E : Type} [MeasurableSpace ι] [AddCommGroup E] [Module ℝ E]
    (N : Nucleo ι E) (μ : Measure ι) {R : (ι → ℝ) → E → Prop},
    Empareja N R μ → ∀ x x' η,
    (∫ y, |N.H y x' - N.H y x| ∂μ) ≤ η → VariacionL1 N R x x' η

def LeyCotaIntegral : Prop :=
  ∀ {ι E : Type} [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Nucleo ι E) (μ : Measure ι) [IsFiniteMeasure μ]
    {R : (ι → ℝ) → E → Prop} {A B m : ℝ},
    Secciones N R → N.q = innerₗ E → Empareja N R μ →
    (∀ x y, |N.H x y| ≤ A) → μ.real univ ≤ m → 0 ≤ B → m * A^2 ≤ B^2 →
    ∀ x, ‖N.c x‖ ≤ B

def franja (j : Fin 6) (u r : ℝ) : Set Linea := {y | y.1 = j ∧ |y.2-u| ≤ r}

structure MasaHojas (μ : Measure Linea) : Prop where
  total : μ.real univ ≤ 6
  banda : ∀ (j : Fin 6) (u r : ℝ), 0 ≤ r → μ.real (franja j u r) ≤ 2*r

/-- Cada una de las seis hojas aporta a lo sumo ocho franjas de radio 2Δ. -/
def LeySaltoIntegral : Prop :=
  ∀ (μ : Measure Linea) [IsFiniteMeasure μ] {P : Perfil} {M : ℝ},
    (∀ x, Integrable (fun y => Hfis P y x) μ) → ControlH P M → MasaHojas μ →
    ∀ i s t, Dom i s → Dom i t →
    (∫ y, |Hfis P y (i,t) - Hfis P y (i,s)| ∂μ) ≤ 390 * M * |t-s|

def LeyVariacionFisica : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (N : Nucleo Linea E) (μ : Measure Linea) [IsFiniteMeasure μ]
    {R : (Linea → ℝ) → E → Prop} {P : Perfil} {M : ℝ},
    Empareja N R μ → N.H = Hfis P → ControlH P M → MasaHojas μ →
    ∀ i s t, Dom i s → Dom i t →
    VariacionL1 N R (i,s) (i,t) (390 * M * |t-s|)

end
end ReinasOperador
