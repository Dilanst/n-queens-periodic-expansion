import ReinasTrayecto.CoercivaMeta

namespace ReinasTrayecto
open ReinasMascara Finset
set_option maxHeartbeats 1800000

theorem proyectada : LeyProyectada := by
  intro r s a p g δ γ _ hb hg v
  let q := ∑ i, g i ^ 2
  let u := ∑ i, g i * v i
  let t := u / q
  let w (i : Fin r) := v i - t * g i
  have ht : t * q = u := div_mul_cancel₀ u hg
  have hw : (∑ i, g i * w i) = 0 := by
    calc
      _ = ∑ i, (g i * v i - t * g i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [w]
        ring
      _ = u - t * q := by rw [sum_sub_distrib,←mul_sum]
      _ = 0 := by rw [ht,sub_self]
  have he : energia a univ p w = energia a univ p v := by
    unfold energia
    refine sum_congr rfl fun i hi => ?_
    have hl : lectura a w i = lectura a v i - t * lectura a g i := by
      unfold lectura
      dsimp only [w]
      rw [sum_sub_distrib,mul_sum]
    rw [hl,hb.nula i hi,mul_zero,sub_zero]
  have hgap := hb.gap w ⟨fun i hi => (hi (mem_univ i)).elim,hw⟩
  rw [he] at hgap
  have hq : t ^ 2 * q = u ^ 2 / q := by
    apply (eq_div_iff hg).mpr
    rw [←ht]
    ring
  have norma : (∑ i, v i ^ 2) = (∑ i, w i ^ 2) + u ^ 2 / q := by
    calc
      _ = ∑ i, (w i ^ 2 + (2*t) * (g i * w i) + t ^ 2 * g i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [w]
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,hw,mul_zero,add_zero,←hq]
  rw [norma,mul_add]
  refine add_le_add (le_trans ?_ hgap) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun i _ => sq_nonneg (w i))
  · have hq0 : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg (g i)
    exact mul_le_of_le_one_left (div_nonneg (sq_nonneg u) hq0) (min_le_right _ _)

end ReinasTrayecto
