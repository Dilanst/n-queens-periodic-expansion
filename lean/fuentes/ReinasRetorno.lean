import ReinasRetorno.Contactos
import ReinasRetorno.Menores

/-! Las hipótesis restantes se exponen por separado para la fila y para la llegada.
Se conserva el enunciado de segundo orden con los mismos exponentes. -/
namespace ReinasRetorno.Cierre
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas
noncomputable section
set_option maxHeartbeats 3800000

theorem fila (filas : B5) : FilaCuarta 3 :=
  ReinasRamas.Paso.transferencia (reduce.mp filas)

theorem llegada (hojas : ReinasRetorno.Hoja.B6) : LlegaTres 2 :=
  ReinasRamas.Llegada.transferencia
    (ReinasEmpareja.Umbral.construye (ReinasNexos.Empalme.alUmbral (ReinasTerna.Hoja.reduce (ReinasRetorno.Hoja.reduce hojas))))

theorem transferencia (filas : B5) (hojas : ReinasRetorno.Hoja.B6) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ⟨fila filas,llegada hojas⟩

theorem objetivo (filas : B5) (hojas : ReinasRetorno.Hoja.B6) :
    ObjetivoFinal ↔ ReinasFibras.Cierre.Interior :=
  ReinasRamas.Cierre.objetivo (reduce.mp filas)
    (ReinasEmpareja.Umbral.construye (ReinasNexos.Empalme.alUmbral (ReinasTerna.Hoja.reduce (ReinasRetorno.Hoja.reduce hojas))))

end
end ReinasRetorno.Cierre
