import ReinasCoste.FilasA
import ReinasCoste.FilasB
import ReinasCoste.FilasC

/-!
# Pruebas: L4 para todas las filas de diagramas y las dos entradas de c₂

La fila de cada coste j ≥ 1 converge sin hipótesis abiertas: con ella, n²𝓑₂ → τ₃. El error o(1/n) de n𝓑₁
queda condicional a `LeyMallaCasillas` y `LeyMayoranteDiadica`.
-/

namespace ReinasCoste

theorem capas : LeyCapasAcotadas := fa_capas brechaFis

theorem l4DiagramaLimite : LeyL4DiagramaLimite :=
  reduccionL4DiagramaLimite campoEnCasillas limiteCasillas capas

theorem l4Limite : LeyL4Limite := reduccionL4Limite l4DiagramaLimite

theorem filasC2Cond (hm : LeyMallaCasillas) (hd : LeyMayoranteDiadica) : LeyFilasC2 :=
  reduccionFilasC2
    (reduccionL4 (reduccionL4Diagrama campoEnCasillas hm capas
      (reduccionMayorante campoEnCasillas hm hd)))
    l4Limite

end ReinasCoste
