import ReinasL2.EnunciadosRango
import ReinasL2.EnunciadosTransferenciaV2
import ReinasL2.EnunciadosVariacion

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

/-- Sólo se comparan pares que pertenecen a la misma hoja cerrada. -/
def Regular (M : ℝ) (f : Linea → ℝ) : Prop :=
  MemLp f 2 tab ∧
  (∀ x, (f x)^2 ≤ 6*M^2) ∧
  ∀ i s t, Dom i s → Dom i t → |f (i,t) - f (i,s)|^2 ≤ 780*M^2*|t-s|

def Prueba (P : Perfil) (M δ : ℝ) : Prop :=
  ∀ f, Regular M f → δ * (∫ x, f x * f x ∂tab) ≤ forma P f

def LeyRegularImagen : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M →
    ∀ u : Espacio, ‖u‖ ≤ 1 → Regular M (imagen P u)

def LeySoloImagen : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {δ : ℝ}, δ ≤ 1 →
    (Piso P δ ↔ ∀ u : Espacio, ‖u‖ ≤ 1 →
      δ * (∫ x, imagen P u x * imagen P u x ∂tab) ≤ forma P (imagen P u))

def LeyRegulares : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M → ∀ {δ : ℝ}, δ ≤ 1 →
    (Piso P δ ↔ Prueba P M δ)

def LeyDatosRegulares : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {M δ : ℝ}, ControlH P M → 0 < δ → δ ≤ 1 →
    (DatosL2 P (columnas P) (operador hp) Representa δ ↔ Prueba P M δ)

end
end ReinasL2
