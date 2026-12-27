import ReinasFormulas.Cierre
import ReinasFormulas.MuestrasK
import ReinasFormulas.Palabras
import ReinasFormulas.LazosM
import ReinasFormulas.FilasM
import ReinasFormulas.FondoTres
import ReinasFormulas.SinUno

/-! # Las constantes de c₃ como límites

Reúne las leyes demostradas aparte. Ninguna hipótesis queda abierta. -/
namespace ReinasTercero

/-- Toda fila estacionaria tiene límite con error o(1/n). -/
theorem leyFilasPlanas : LeyFilasPlanas :=
  reduccionFilasPlanas leyRaizMuestra leyMargenMuestra leyRespuestaMuestra leyCasillasMuestra
    (reduccionLazosMuestra leyRaizMuestra leyPalabrasMuestra)

/-- `thm:third`, con sus constantes como límites. -/
theorem formulaTercero : FormulaTercero := (reduccionFormula leyFilasPlanas leyFondoTres).1

/-- B₀ y B₂ como límites de combinaciones de valores de la primera fila. -/
theorem formulaLimites : FormulaLimites := (reduccionFormula leyFilasPlanas leyFondoTres).2

/-- (E2) completa: 𝒜_(j,0) constante y 𝒜_(j,1) = 0 en todas las filas. -/
theorem filasSinUno : SinUno := sinUno leyFilasPlanas

end ReinasTercero
#print axioms ReinasTercero.leyFilasPlanas
#print axioms ReinasTercero.formulaTercero
#print axioms ReinasTercero.formulaLimites
#print axioms ReinasTercero.filasSinUno
