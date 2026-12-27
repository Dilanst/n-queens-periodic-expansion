import ReinasComparacion.CorolarioMeta
import Mathlib.Analysis.Normed.Group.Continuity

namespace ReinasComparacion
open Filter Topology
noncomputable section

/-- Resto de segundo orden de la exponencial en `[-1, 1]`. -/
theorem resto_exp {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 2/9 * |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  have hc : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) = 2/9 := by
    norm_num [Nat.factorial]
  have e : Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) := by ring
  rw [e]
  calc |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) /
        ((Nat.factorial 3 : ℕ) * (3 : ℕ))) := by exact_mod_cast h
    _ = 2/9 * |x| ^ 3 := by rw [hc]; ring

theorem corolario : LeyCorolario := by
  intro R a b cerr he hR
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.cast_ne_zero.mpr (by omega)
  -- n R(n) → a.
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop (𝓝 a) := by
    have t := (tendsto_const_nhds (x := a)).add
      ((hinv.mul he).add ((tendsto_const_nhds (x := b)).mul hinv))
    rw [mul_zero, mul_zero, add_zero, add_zero] at t
    refine t.congr' ?_
    filter_upwards [ev] with n hn
    field_simp
    ring
  have hac : a = cerr := tendsto_nhds_unique h1 hR
  subst hac
  -- n² (R(n) - a/n) → b.
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (R n - a / n)) atTop (𝓝 b) := by
    have t := he.add (tendsto_const_nhds (x := b))
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [ev] with n hn
    field_simp
    ring
  refine ⟨rfl, h2, ?_⟩
  -- R(n) → 0.
  have hx : Tendsto R atTop (𝓝 0) := by
    have t := hR.mul hinv
    rw [mul_zero] at t
    refine t.congr' ?_
    filter_upwards [ev] with n hn
    field_simp
  have hcerca : ∀ᶠ n : ℕ in atTop, |R n| ≤ 1 := by
    filter_upwards [hx.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with n hn
    simpa [Real.dist_eq] using hn
  -- El resto de segundo orden, multiplicado por n², tiende a cero.
  have hres : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.exp (R n) - 1 - R n - R n ^ 2 / 2))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 2/9 * ((n : ℝ) * R n) ^ 2 * |R n|) atTop (𝓝 0) := by
      have t := ((tendsto_const_nhds (x := (2/9 : ℝ))).mul (hR.pow 2)).mul hx.abs
      simpa using t
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hcerca] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) ^ 2 * |Real.exp (R n) - 1 - R n - R n ^ 2 / 2|
        ≤ (n : ℝ) ^ 2 * (2/9 * |R n| ^ 3) := by
          gcongr
          exact resto_exp hn
      _ = 2/9 * ((n : ℝ) * R n) ^ 2 * |R n| := by
          rw [show |R n| ^ 3 = R n ^ 2 * |R n| by
            rw [pow_succ, sq_abs]]
          ring
  have t := (h2.add ((hR.pow 2).div_const 2)).add hres
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [ev] with n hn
  field_simp
  ring

end
end ReinasComparacion
