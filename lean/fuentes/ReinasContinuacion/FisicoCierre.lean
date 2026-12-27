import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.FisicoEnsamblaje
import ReinasContinuacion.FisicoPuntos
import ReinasContinuacion.FisicoOrigen

/-!
# Cierre: las leyes finitas sin hipótesis de otras piezas

Las piezas 1 y 3 demuestran sin hipótesis `inicioFisico`, `mallaFisica`, `formulaFisica` y `accionPoisson`,
así que los condicionales de las piezas 2 y 4 quedan sin hipótesis. Siguen abiertas las leyes profundas (perfil de masa uno, puntos, familia de la raíz, B3, cota de lazos, vacancias, A5c,
A5e, B5, B6 y B7).
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2

/-- B8. -/
theorem baseFisica : LeyBaseFisica := baseFisicaCond inicioFisico

/-- H3f: las dos derivas físicas dan `MallasFirmadas` para el proceso físico. -/
theorem firmadasFisicas : LeyFirmadasFisicas := firmadasFisicasCond mallaFisica

/-- B34. -/
theorem interiorFisico : LeyInteriorFisico := interiorFisicoCond formulaFisica

/-- H2f: los campos físicos dan `BaseTC` para el proceso físico. -/
theorem baseDesdeCampos : LeyBaseDesdeCampos := baseDesdeCamposCond inicioFisico formulaFisica

/-- F3c: el predictor físico es el predictor canónico. -/
theorem leyPredictorCanonico : LeyPredictorCanonico := predictorCanonicoCond accionPoisson

end ReinasFila.Fisico
