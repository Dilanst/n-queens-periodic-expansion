import ReinasRecorte.Palabras

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Cota común de las composiciones positivas con a+1 unidades de grado.
    La longitud p es j+1. Se puede conservar 1/p o 1/p! en el dato. -/
theorem sumaLongitudes {a : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (hv : ∀ j ≤ a, v j ≤ (a.choose j : ℝ) * B^(a+1)) :
    (∑ j ∈ range (a+1), v j) ≤ (2*B)^(a+1) / 2 := by
  have H : (∑ j ∈ range (a+1), (a.choose j : ℝ)) = (2:ℝ)^a := by
    exact_mod_cast Nat.sum_range_choose a
  calc
    _ ≤ ∑ j ∈ range (a+1), (a.choose j : ℝ)*B^(a+1) :=
      Finset.sum_le_sum fun j hj => hv j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [← sum_mul,H,mul_pow,pow_succ (2:ℝ)]; ring

def PorLongitud (W : Palabras) (a s : ℕ) (r C : ℝ) : Prop :=
  (∀ i ∈ W.indices, (W.letras i).sum ≤ a+1 ∧ 0 < (W.letras i).length ∧
     (W.letras i).length ≤ a+1) ∧
  ∀ j ≤ a, (∑ i ∈ W.indices, if (W.letras i).length = j+1 then ‖W.amplitud i‖ else 0) ≤
    (a.choose j : ℝ) * ((2*r) * (2*C*s))^(a+1)

theorem pagaLog {a s : ℕ} {W : Palabras} {r C : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hd : 32*r*C ≤ 1) (h : PorLongitud W a s r C) : Admisible W a s := by
  refine ⟨fun i hi => (h.1 i hi).1,?_⟩
  have hsum := sumaLongitudes h.2
  rw [sum_comm] at hsum
  refine le_trans ?_ (le_trans hsum ?_)
  · refine sum_le_sum ?_
    intro i hi
    obtain ⟨_,h₁,h₂⟩ := h.1 i hi
    rw [sum_eq_single_of_mem ((W.letras i).length-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro j _ hj
      exact if_neg (by omega)
  · have hu : 2*(2*r*(2*C*s)) ≤ (s:ℝ)/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) s)]
    exact (half_le_self (by positivity : 0 ≤ (2*(2*r*(2*C*(s:ℝ))))^(a+1))).trans
      (pow_le_pow_left₀ (by positivity) hu _)

end
end ReinasRecorte
