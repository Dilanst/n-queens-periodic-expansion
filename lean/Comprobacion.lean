import Puente
import FormulaSegundo
import ExistenciaC2
import PuenteK
import TerceroFinal
import ReinasFormulas.Final
import Corolario3

/-! Shows the statements and the axioms on which their proofs depend.
Usage: `lake env lean Comprobacion.lean` after `lake build`. -/

#print Elemental.EnunciadoK
#print Elemental.EnunciadoTercero
#print ReinasTercero.FormulaTercero
#print ReinasTercero.FormulaLimites
#check @Puente.finalK
#print axioms Puente.finalK
#check @Puente.terceroFinal
#print axioms Puente.terceroFinal
#check @ReinasTercero.formulaTercero
#print axioms ReinasTercero.formulaTercero
#check @ReinasTercero.formulaLimites
#print axioms ReinasTercero.formulaLimites
#check @Puente.periodosFinal
#print axioms Puente.periodosFinal
#check @Elemental.periodoPar
#print axioms Elemental.periodoPar
