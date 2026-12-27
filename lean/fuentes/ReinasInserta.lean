import ReinasInserta.Filas
import ReinasInserta.TrazasMalla

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Ambos pasos usan exactamente los mismos cuatro parámetros.
Los órdenes auxiliares anteriores a la reducción pueden ser distintos. -/
theorem transferenciaConjunta (hf : ExteriorMascaras) (hi : InterioresBosque) :
    LeyPasoFis Λlazos 1 1 1 0 ∧ LeyLlegadaFis Λlazos 1 1 1 0 :=
  ⟨pasoDeTres (filaCuartaDeMascaras hf),llegadaDeDos (llegadaDelBosque hi)⟩

theorem antesDelCorte (h : ExteriorMascaras) : FilaComun :=
  (comunIff localUniforme).mp ((firmaIff localUniforme 3).mp (filaCuartaDeMascaras h))

theorem despuesDelCorte (h : InterioresBosque) : IntegralTres :=
  integralTresIff.mp (margenIff.mp (llegadaDelBosque h))

/-- Implicación condicional. No se ha construido todavía ninguno de
los tres argumentos para todas las máscaras y mallas del problema. -/
theorem c2PorInserciones (hf : ExteriorMascaras) (hi : InterioresBosque)
    (hm : MallaPares) : ObjetivoFinal :=
  c2Unido (antesDelCorte hf) (despuesDelCorte hi) (mallaParesIff.mpr hm)

end
end ReinasInserta
