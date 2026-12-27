import ReinasOperador.EnunciadosHilbertIntegral
import ReinasOperador.EnunciadosHojas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ReinasOperador
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def finHoja (j : Fin 6) := origenHoja j + anchoHoja j
def intervalo (j : Fin 6) := Ioc (origenHoja j) (finHoja j)
def escHoja (j : Fin 6) := ENNReal.ofReal (1/anchoHoja j)
def simple (j : Fin 6) : Measure Linea :=
  Measure.map (Prod.mk j) (volume.restrict (intervalo j))
def medidaHoja (j : Fin 6) : Measure Linea := escHoja j • simple j
def tab : Measure Linea := ∑ j : Fin 6, medidaHoja j

def LeyMasaUna : Prop :=
  ∀ j, medidaHoja j univ = 1

def LeyMasa : Prop := tab univ = 6 ∧ MasaHojas tab

def LeyIntegralTab : Prop :=
  ∀ f : Linea → ℝ, Integrable f tab →
   (∀ j, IntervalIntegrable (fun z => f (j,z)) volume (origenHoja j) (finHoja j)) ∧
   (∫ x, f x ∂tab) =
      ∑ j : Fin 6, (1 / anchoHoja j) * ∫ z in origenHoja j..finHoja j, f (j,z)

end
end ReinasOperador
