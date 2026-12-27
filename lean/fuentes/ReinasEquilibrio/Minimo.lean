import ReinasEquilibrio.MinBase
import ReinasEquilibrio.MinVariacion

namespace ReinasEquilibrio
open ReinasEnergia Finset Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ}

theorem minDeGlobal {x : Tabla n} (hn : 128 ≤ n) (hc : Caja x) (hb : costo x ≤ 5*(n:ℝ)^2)
    (hm : ∀ y : Tabla n, Caja y → costo x ≤ costo y) : Minimo x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hr,hc,hd,ha⟩ := hc
  refine ⟨⟨hr,hc,hd,ha⟩,hb,?_,?_,?_,?_⟩
  · intro k
    refine minKkt (hr k) ?_ hn' ?_
    · exact sum_nonneg fun j _ => (Real.exp_pos _).le
    intro t ht
    rw [← minCambioR]
    exact sub_nonneg.mpr (hm _ ⟨minDentro hr ht,hc,hd,ha⟩)
  · intro k
    refine minKkt (hc k) ?_ hn' ?_
    · exact sum_nonneg fun i _ => (Real.exp_pos _).le
    intro t ht
    rw [← minCambioC]
    exact sub_nonneg.mpr (hm _ ⟨hr,minDentro hc ht,hd,ha⟩)
  · intro k
    refine minKkt (hd k) (add_nonneg (minFibraPos x idD k) (by positivity)) hn' ?_
    intro t ht
    rw [← minCambioD]
    exact sub_nonneg.mpr (hm _ ⟨hr,hc,minDentro hd ht,ha⟩)
  · intro k
    refine minKkt (ha k) (add_nonneg (minFibraPos x idA k) (by positivity)) hn' ?_
    intro t ht
    rw [← minCambioA]
    exact sub_nonneg.mpr (hm _ ⟨hr,hc,hd,minDentro ha ht⟩)

theorem minimo : LeyMinimo := by
  intro n hn
  obtain ⟨x,hc,hb,hm⟩ := minExiste n
  exact ⟨x,minDeGlobal hn hc hb hm⟩

end
end ReinasEquilibrio
