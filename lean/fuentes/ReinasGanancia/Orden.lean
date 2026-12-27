import ReinasGanancia.EnunciadosOrden
import ReinasExistencia.Ruta

namespace ReinasGanancia
open ReinasExistencia ReinasAnaliticas Finset

/-- Cada partición cuenta todas las soluciones una vez. La suma de pesos
iguala uno, por lo que tampoco aparece multiplicidad al promediarlas. -/
theorem OrdenParticion : LeyOrdenParticion := by
  intro n D
  calc
    Q n = (∑ i ∈ D.s, D.peso i) * Q n := by rw [D.unidad, one_mul]
    _ = ∑ i ∈ D.s, D.peso i * Q n := Finset.sum_mul _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg (fun q => D.peso i * q)
        (particion ((D.ruta i).s (D.ruta i).T) (D.ruta i).π (D.ruta i).cubre)

/-- El orden elegido tiene peso estrictamente positivo. En particular,
no se recurre a las estimaciones de ningún orden de peso nulo. -/
theorem OrdenSeleccion : LeyOrdenSeleccion := by
  intro n D η hm
  have total : (∑ _i ∈ D.s, (0:ℝ)) < ∑ i ∈ D.s, D.peso i := by
    rw [Finset.sum_const_zero, D.unidad]
    exact zero_lt_one
  obtain ⟨j, hj, hp⟩ := Finset.exists_lt_of_sum_lt total
  by_contra h
  have estricta (i : D.ι) (hi : i ∈ D.s) (hpos : 0 < D.peso i) :
      D.peso i * η < D.peso i * excepcion (D.ruta i) := by
    apply mul_lt_mul_of_pos_left _ hpos
    exact lt_of_not_ge (fun he => h ⟨i, hi, hpos, he⟩)
  have hlt : η < OrdenMedia D := by
    calc
      η = (∑ i ∈ D.s, D.peso i) * η := by rw [D.unidad, one_mul]
      _ = ∑ i ∈ D.s, D.peso i * η := Finset.sum_mul _ _ _
      _ < ∑ i ∈ D.s, D.peso i * excepcion (D.ruta i) := by
        refine Finset.sum_lt_sum ?_ ⟨j, hj, estricta j hj hp⟩
        intro i hi
        rcases (D.noNeg i hi).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact (estricta i hi hpos).le
  exact (not_lt_of_ge hm) hlt

/-- La selección usa la media exacta, no su cota asintótica. Así queda
fijado un solo motor para todos los órdenes de precisión solicitados. -/
theorem OrdenReduce : LeyOrdenReduce := by
  intro D ℓ u hroot hrutas
  let e := fun J n => Classical.choose (OrdenSeleccion (D J n) le_rfl)
  let M : Motor := fun J n => (D J n).ruta (e J n)
  have he (J n : ℕ) : e J n ∈ (D J n).s ∧ 0 < (D J n).peso (e J n) ∧
      excepcion (M J n) ≤ OrdenMedia (D J n) :=
    Classical.choose_spec (OrdenSeleccion (D J n) le_rfl)
  have hp (J n : ℕ) : (M J n).p = (D J n).p := (D J n).raiz _ (he J n).1
  refine ⟨M, ?_, ?_, ?_⟩
  · intro J hJ
    simp only [hp]
    exact hroot J hJ
  · intro K hK
    obtain ⟨J, C, A, c, b, N, hJ, hC, hA, hc, hb, hN⟩ := hrutas K hK
    refine ⟨J, C, A, c, b, N, hJ, hC, hA, hc, hb, ?_⟩
    intro n hn hnpos
    obtain ⟨hm, huni⟩ := hN n hn hnpos
    obtain ⟨hi, hpos, hexc⟩ := he J n
    obtain ⟨hT, hTn, hfilas, hbuenas, hmalas⟩ := huni (e J n) hi hpos
    exact ⟨hT, hTn, hfilas, hbuenas, hexc.trans hm, hmalas⟩
  · intro J n
    obtain ⟨hi, hpos, hexc⟩ := he J n
    exact ⟨hp J n, hexc, e J n, hi, hpos, rfl⟩

/-- La transferencia queda condicionada a la expansión de la raíz,
las estimaciones sobre los recorridos y los cortes de malla. -/
theorem OrdenTransferencia : LeyOrdenTransferencia := by
  intro D ℓ u hroot hrutas hm
  obtain ⟨M, hr, ht, _⟩ := OrdenReduce D ℓ u hroot hrutas
  have hloc := reduccion M ℓ u hr ht hm
  exact ⟨hloc, transferencia ℓ u hloc⟩

end ReinasGanancia
