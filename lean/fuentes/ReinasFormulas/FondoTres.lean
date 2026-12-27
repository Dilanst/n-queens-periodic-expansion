import ReinasFormulas.FondoTresC
import ReinasFormulas.FondoTresD
import ReinasFormulas.FondoTresF

/-! # En el coste tres el fondo de torres da −1/360, el coeficiente de Stirling

𝓑₃ del tablero de torres es U₃ + V₃ − V₁V₂ + V₁³/3, con U₃ = −143/2880, V₁ = 3/8, V₂ = −7/128 y V₃ = 9/1024. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasConjunto ReinasPuente
open ReinasC2Articulo
open scoped Classical
noncomputable section

namespace FondoTres

theorem ft_U3 : Fondo.vacio 3 = -143/2880 := by
  rw [ft_vacio,ft_b6,ReinasC2Filas.Momentos.sumaUno,ReinasC2Filas.Momentos.sumaDos]
  norm_num

theorem ft_torres : torresB 3 1 = -1/360 := by
  have s : Icc 1 (3:ℕ) = {1,2,3} := by decide
  rw [torresB,ReinasCoste.B,s,sum_insert (by decide),sum_insert (by decide),sum_singleton,Fondo.suma,ft_U3]
  norm_num [composiciones,List.range_succ,MarcaFondo.uno,MarcaFondo.dos,ft_V3]

end FondoTres

/-- En el coste tres los dos fondos coinciden. -/
theorem leyFondoTres : LeyFondoTres := by
  change ReinasEnergia.coefStirling 3 - torresB 3 1 = 0
  rw [FondoTres.ft_stirling,FondoTres.ft_torres,sub_self]

end
end ReinasTercero
#print axioms ReinasTercero.leyFondoTres
