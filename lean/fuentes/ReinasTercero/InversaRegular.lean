import ReinasTercero.InversaRegularC

/-! # La inversa de I + H_n conserva los vectores de líneas regulares: `ReduccionInversa`. Demostrada.

Con S = 3, `co_accion` da X m = m + h A_n m + O(1/n³), con A_n un polinomio normalizado en los cruces y el
residuo. Los dos conservan los vectores regulares, y con ellos todas las palabras. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
noncomputable section

theorem reduccionInversa : ReduccionInversa := by
  intro hM hL hPer P hp T hT hcerca m hm
  obtain ⟨L,h1,h2,h⟩ := co_inversa hp
  obtain ⟨C,N,hC,h⟩ := h 3 T hcerca
  obtain ⟨B,N',hB,hb⟩ := ir_acotado hm
  have hA := ir_polinomio (hp := hp) (ir_cruces hM hL hT) (ir_residuo hL hPer le_rfl h1 h2)
  exact (hm.co_mas (hA m hm)).co_error (C := 6*C*B) (N := max N N') (by positivity) fun n hn hp' l =>
    co_accion hp' hC (h n (le_of_max_le_left hn) hp') (hb n (le_of_max_le_right hn) hp') l

end
end ReinasTercero
#print axioms ReinasTercero.reduccionInversa
