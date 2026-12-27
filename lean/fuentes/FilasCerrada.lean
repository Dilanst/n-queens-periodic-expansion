import EnsamblaFilas
import CatalogoR6
import RaizR6
import GaussR6
import FisicaR6

/-!
# `filas`, cerrada

Une las cuatro entregas: la ley de pesos para toda trayectoria con datos locales y la igualdad `filas` para el
padre y todas las hijas. No queda ninguna hipótesis.
-/

namespace FilasR6

/-- Las cinco leyes, juntas. -/
theorem absorcionYNudos : LeyAbsorcion ∧ LeyNudos := Gau.entrega Raiz.leyPaso
theorem leyFisica : LeyFisica := Fis.entrega absorcionYNudos.2

/-- La ley general de pesos, sin hipótesis abiertas. -/
theorem leyPesosCerrada : LeyPesos :=
  leyPesos Raiz.leyRaiz Cat.leyCatalogo Raiz.leyOrden absorcionYNudos.1 leyFisica

/-- La identidad de coeficientes del padre y de todas las hijas. -/
theorem filasCerrada : ReinasC2Absorcion.filas :=
  filas Raiz.leyRaiz Cat.leyCatalogo Raiz.leyOrden absorcionYNudos.1 leyFisica leyRama

end FilasR6

example : ReinasC2Absorcion.filas := FilasR6.filasCerrada
#print axioms FilasR6.leyPesosCerrada
#print axioms FilasR6.filasCerrada
