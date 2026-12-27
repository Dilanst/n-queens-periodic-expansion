import ReinasL2.EnunciadosClases
import ReinasL2.EnunciadosFubini

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

def accion (P : Perfil) (v : Espacio) := clase (imagen P v)

def LeyIntegralPuntual : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ v x,
    imagen P v x = ∫ y, Hfis P y x * v y ∂tab
def LeyCotaPuntual : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M → ∀ v x,
    (imagen P v x)^2 ≤ (6*M^2)*‖v‖^2
def LeyAccion : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ v : Espacio, Representa (imagen P v) (accion P v)
def LeySumaAccion : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ u v : Espacio, accion P (u+v) = accion P u + accion P v
def LeyEscalarAccion : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ (t : ℝ) (v : Espacio), accion P (t • v) = t • accion P v
def LeyCotaAccion : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M → ∀ v, ‖accion P v‖ ≤ 6*M*‖v‖
def LeyLineal : Prop :=
  ∀ {P : Perfil}, Fisico P →
    ∃ K : Espacio →L[ℝ] Espacio, (∀ v, K v = accion P v) ∧ (∀ {M}, ControlH P M → ‖K‖ ≤ 6*M)
def LeyAdjunto : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ u v, innerₗ Espacio (accion P u) v = innerₗ Espacio u (accion P v)
end
end ReinasL2
