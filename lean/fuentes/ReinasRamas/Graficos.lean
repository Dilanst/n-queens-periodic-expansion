import ReinasRamas.Promedio
import ReinasFibras.Mayorante

namespace ReinasRamas.Color
open Finset ReinasFibras.Hoja ReinasFibras.Ramas
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {j s r : ℕ} {D : Fin s → Fin s → ℝ} {X δ U : ℝ}

theorem desdobla (j : ℕ) : sinFijos j = desorden j ×ˢ desorden j := by
  ext p
  simp only [sinFijos,mem_filter,mem_univ,true_and,mem_product,sinPuntos]

theorem dosPorCiclo (σ : Orden j) : 2*σ.cycleType.card ≤ j := by
  have hc (m : Multiset ℕ) (h : ∀ n ∈ m, 2 ≤ n) : 2*m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons i m ih =>
      have hi := h i (Multiset.mem_cons_self _ _)
      have ht := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
      rw [Multiset.card_cons,Multiset.sum_cons]
      omega
  have hv := hc σ.cycleType (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)
  rw [Equiv.Perm.sum_cycleType] at hv
  exact hv.trans ((card_le_univ _).trans_eq (Fintype.card_fin j))

theorem escalaExceso (σ τ : Orden j) {t : ℝ} (ht : 0 < t) :
    (t⁻¹)^(j-σ.cycleType.card-τ.cycleType.card) =
      (t^σ.cycleType.card * t^τ.cycleType.card) / t^j := by
  have h : σ.cycleType.card + τ.cycleType.card +
      (j-σ.cycleType.card-τ.cycleType.card) = j := by
    have h₁ := dosPorCiclo σ
    have h₂ := dosPorCiclo τ
    omega
  rw [inv_pow,← pow_add,← one_div,div_eq_div_iff (by positivity) (by positivity),
    one_mul,← pow_add,h]

/-- Se promedian las asignaciones de colores antes de sumar los grados.
    La penalización por las componentes circulares es polinómica en j
    aunque el número de componentes pueda crecer linealmente. -/
theorem gastoColores (hs : 0 < s) (hx : 0 ≤ X) (hδ : 0 ≤ δ) (hu : 0 < U)
    (hg : ∀ σ τ : Orden j, (∀ i, σ i ≠ i) → (∀ i, τ i ≠ i) →
      |grafo D σ τ| ≤ colores r σ τ * δ^j *
        (U^3/(s:ℝ))^(j-σ.cycleType.card-τ.cycleType.card)) :
    gasto D X j ≤ ((j:ℝ)+1)^(r+1) * majorada (X*δ) ((s:ℝ)/U^3) (H ((s:ℝ)/U^3)) j := by
  let t := (s:ℝ)/U^3
  have ht : 0 < t := by unfold t; positivity
  have he : U^3/(s:ℝ) = t⁻¹ := by rw [show t = (s:ℝ)/U^3 from rfl,inv_div]
  have hm : (∑ p ∈ sinFijos j, |grafo D p.1 p.2|) ≤
      δ^j/t^j * (((j:ℝ)+1)^(r+1) * H t j ^ 2) := by
    rw [desdobla,sum_product]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (promedio ht.le j r)
      (show 0 ≤ δ^j/t^j by positivity))
    rw [mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    rw [mul_sum]
    refine sum_le_sum fun τ hτ => ?_
    refine (hg σ τ (sinPuntos.mp hσ) (sinPuntos.mp hτ)).trans (le_of_eq ?_)
    rw [he,escalaExceso σ τ ht]
    ring
  rw [gasto,abs_of_nonneg hx]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (pow_nonneg hx j)) (Nat.cast_nonneg _)).trans_eq ?_
  unfold majorada
  rw [mul_pow]
  unfold t
  ring

end
end ReinasRamas.Color
