import ReinasExistencia.Fibras
import ReinasExistencia.Transferencia
import ReinasExistencia.Inicio

namespace ReinasExistencia
open ReinasAnaliticas

/-- Aplicación del lema de unicidad ya verificado.
La prueba construye primero los coeficientes, sin usar su unicidad
para suponer la existencia del desarrollo. -/
theorem existenciaLocal : ExistenciaLocal := by
  intro R u ht hm
  obtain ⟨A,hA⟩ := compatible u hm
  have hd := teoremaDiagonal R u A ht hA
  exact ⟨A,hA,hd,fun a ha => unicidad R a (Diagonal A) ha hd⟩

/-- Resultado condicional para Q definido por las permutaciones legales.
Quedan a la vista las dos obligaciones analíticas. -/
theorem reinas : LeyReinas := by
  intro ℓ u localH red
  obtain ⟨positivo, ht⟩ := transferencia ℓ u localH
  obtain ⟨A,hA,des,hu⟩ := existenciaLocal _ u ht (eliminacion u red)
  refine ⟨positivo,A,hA,des,hu,?_⟩
  intro t hpl
  apply primeras A t
  · intro j hj
    exact (inicio (hA j hj 1) (hpl j hj)).1
  · intro j hj
    exact (inicio (hA j hj 1) (hpl j hj)).2.1

end ReinasExistencia
