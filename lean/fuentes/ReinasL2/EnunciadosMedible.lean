import ReinasOperador.EnunciadosCruces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia Set

def LeyExtensionMedible : Prop :=
  ∀ {a b : ℝ} {f : ℝ → ℝ}, a ≤ b → (∃ B, Cero a b B f) →
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ t ∈ Icc a b, g t = f t

def LeyPuntosMedibles : Prop :=
  Measurable (fun q : Linea × Linea => puntoX (recta q.1 q.2.1) q.2.2) ∧
  Measurable (fun q : Linea × Linea => puntoY (recta q.1 q.2.1) q.2.2)

def LeyActivoMedible : Prop :=
  MeasurableSet {q : Linea × Linea | q.2.2 ∈ activo q.1 q.2.1}

def LeyMedibleH : Prop :=
  ∀ {P : Perfil}, Fisico P →
    Measurable (fun q : Linea × Linea => Hfis P q.1 q.2)

end ReinasL2
