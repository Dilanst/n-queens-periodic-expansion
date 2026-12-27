import ReinasContinuacion.Parcelas
import ReinasContinuacion.Firmado

/-!
# Cierre: el resto firmado sin hipótesis de la parte 1

Las tres leyes de la parte 1 que pide el ensamblaje (`encierraCaja`, `saltoCaja` y `cotaCaja`) ya están
demostradas, así que los tres condicionales de `Firmado` quedan sin hipótesis. Con `cierreFirmado`, la
hipótesis H3 del cierre se sustituye por `MallasFirmadas`, cuyas únicas partes profundas son `DerivaCajas` y
`DerivaLineas`.
-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2

/-- El resto firmado cumple la deriva con tolerancia. -/
theorem leyRestoFirmado : LeyRestoFirmado := leyRestoFirmadoCond encierraCaja saltoCaja cotaCaja

/-- `MallasFirmadas` da `MallasRestoTol`. -/
theorem firmadas : LeyFirmadas := firmadasCond encierraCaja saltoCaja cotaCaja

/-- Criterio de cierre con `MallasFirmadas` en lugar de H3. -/
theorem cierreFirmado : LeyCierreFirmado := cierreFirmadoCond encierraCaja saltoCaja cotaCaja

end ReinasFila
