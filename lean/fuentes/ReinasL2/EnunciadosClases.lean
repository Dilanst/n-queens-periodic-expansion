import SoporteL2.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import ReinasOperador.EnunciadosEnlaceEnergia
import ReinasOperador.Medida
import ReinasOperador.SeccionH
import ReinasL2.EnunciadosMedible

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory Set Filter
noncomputable section

abbrev Espacio := Lp ℝ 2 tab
def Representa (f : Linea → ℝ) (u : Espacio) : Prop :=
  MemLp f 2 tab ∧ f =ᵐ[tab] (u : Linea → ℝ)

open scoped Classical in
def clase (f : Linea → ℝ) : Espacio :=
  if h : MemLp f 2 tab then h.toLp f else 0

def columnas (P : Perfil) (y : Linea) : Espacio := clase (fun x => Hfis P x y)
def imagen (P : Perfil) (u : Espacio) (x : Linea) := innerₗ Espacio (columnas P x) u

def LeyFinita : Prop := IsFiniteMeasure tab
def LeyRepresenta : Prop := ∀ {f : Linea → ℝ}, MemLp f 2 tab → Representa f (clase f)
def LeyCanonica : Prop := ∀ u : Espacio, Representa (fun x => u x) u
def LeyResta : Prop := ∀ f g u v, Representa f u → Representa g v →
    Representa (fun x => f x - g x) (u-v)
def LeyIntegralClase : Prop := ∀ {f g u v}, Representa f u → Representa g v →
    Integrable (fun x => f x * g x) tab ∧ innerₗ Espacio u v = ∫ x, f x * g x ∂tab
def LeyIntegrableClase : Prop := ∀ u : Espacio, Integrable (fun y => u y) tab
def LeyCuadrado : Prop := ∀ {f u}, Representa f u →
    ∀ {D : ℝ}, (∀ x, (f x)^2 ≤ D) → ‖u‖^2 ≤ 6*D
def LeyFila : Prop := ∀ {P : Perfil}, Fisico P →
    ∀ y, Representa (fun x => Hfis P x y) (columnas P y)
def LeyIntegrable : Prop := ∀ {P : Perfil}, Fisico P → ∀ x, Integrable (fun y => Hfis P y x) tab
def LeyPar : Prop := ∀ {P : Perfil}, Fisico P → ∀ x f v, Representa f v →
    Integrable (fun y => Hfis P y x * f y) tab ∧
    innerₗ Espacio (columnas P x) v = ∫ y, Hfis P y x * f y ∂tab
def LeyCotaCol : Prop := ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M →
    ∀ y, ‖columnas P y‖^2 ≤ 6*M^2

end
end ReinasL2
