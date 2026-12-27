import ReinasMalla.EnsamblaMalla
import ReinasMalla.SumaEtiqueta
import ReinasMalla.DebilFuerte
import ReinasMalla.Gana
import ReinasMalla.Iteradas
import ReinasMalla.Masas
import ReinasMalla.EstacionariasF

/-!
# El desarrollo de log Q(n) en potencias de 1/n, a todo orden y sin hipótesis

Une las seis leyes del bloque de malla con la transferencia a todo orden. El último teorema lleva su enunciado
a la vista: es `thm:periodic`, para el predictor canónico.
-/
namespace ReinasMalla
open Finset ReinasExistencia ReinasEnergia ReinasFila.Fisico ReinasPuente ReinasAnaliticas
noncomputable section

/-- Las filas estacionarias y todos los diagramas se desarrollan en 1/n con coeficientes periódicos. -/
theorem mallasFisicas : Mallas (estacionarios Efis Lfis bfis) ∧ MallasDiagramas :=
  dosEnunciados leySuma leyDebilFuerte leyGana leyIteradas reduccionMasas reduccionEstacionarias

/-- La transferencia y el triángulo de coeficientes, a todo orden. -/
theorem todoOrden : TodosK :=
  todosK leySuma leyDebilFuerte leyGana leyIteradas reduccionMasas reduccionEstacionarias

/-- Existe una única sucesión de coeficientes periódicos con resto O(n^(-K-1)) para cada K fijo. -/
theorem serieUnica : ∃! c, RevisionMallas.EsSerie c := (RevisionMallas.articulo todoOrden).2.1

/-- El enunciado completo, sin abreviaturas. Los periodos dependen de s; la constante y el umbral, de K. -/
theorem desarrollo : ∃ c : ℕ → ℤ → ℝ,
    (∀ s : ℕ, 1 ≤ s → ∃ p : ℕ, 0 < p ∧ ∀ z : ℤ, c s (z+p) = c s z) ∧
    (∃ u v : ℝ, (∀ z, c 1 z = u) ∧ ∀ z, c 2 z = v) ∧
    ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n → 0 < Q n ∧
      |Real.log (Q n) - predictorCanonico n - ∑ i ∈ range K, c (i+1) n/(n:ℝ)^(i+1)| ≤ C/(n:ℝ)^(K+1) := by
  obtain ⟨⟨M,hM⟩,⟨c,hc,_⟩,u,v,_,h⟩ := RevisionMallas.articulo todoOrden
  refine ⟨c,hc.2.1,⟨_,_,fun z => (h c hc z).1,fun z => (h c hc z).2⟩,fun K hK => ?_⟩
  obtain ⟨C,N,hC,hN⟩ := hc.2.2 K hK
  exact ⟨C,max M N,hC,fun n hn hp => ⟨hM n (le_of_max_le_left hn),hN n (le_of_max_le_right hn) hp⟩⟩

end
end ReinasMalla
#print axioms ReinasMalla.mallasFisicas
#print axioms ReinasMalla.todoOrden
#print axioms ReinasMalla.serieUnica
#print axioms ReinasMalla.desarrollo
