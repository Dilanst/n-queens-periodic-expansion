import ReinasEstabilidad.RadioMeta

namespace ReinasEstabilidad
open ReinasEnergia ReinasExistencia Finset Filter
open scoped Topology
noncomputable section

/-- Las diferencias de dos sumas consecutivas recuperan cada coeficiente. -/
theorem coefPorRadio {c : ℕ → ℝ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ k : ℕ, |∑ i ∈ range k, c i * r^i| ≤ M) (j : ℕ) :
    |c j| ≤ 2*M*(1/r)^j := by
  have ht := (abs_sub (∑ i ∈ range (j+1), c i * r^i)
    (∑ i ∈ range j, c i * r^i)).trans (add_le_add (h (j+1)) (h j))
  rw [sum_range_succ,add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos hr _),← two_mul] at ht
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (pow_pos hr j)).mpr ht

/-- El control geométrico entrega convergencia absoluta en el intervalo abierto. -/
theorem serieInterior {c : ℕ → ℝ} {r M x : ℝ} (hr : 0 < r) (hx : |x| < r)
    (h : ∀ j, |c j| ≤ M*(1/r)^j) : Summable (fun j => c j * x^j) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ |x|/r)
    ((div_lt_one hr).mpr hx)
  refine Summable.of_norm_bounded _ (hg.mul_left M) ?_
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_pow,show |x|/r = 1/r*|x| by ring,
    mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (by positivity)

theorem sumaPorRadio : LeyRadio := by
  rintro u ⟨r,M,N,hr,hM,h⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
  refine ⟨2*M,1/r,max N K,by positivity,by positivity,?_⟩
  intro n hn hn'
  obtain ⟨hb,hv⟩ := h n (le_of_max_le_left hn) hn'
  have hc := coefPorRadio (c:=fun j => u.coef j n) hr hb
  refine ⟨?_,hc⟩
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn'
  have hx : |1/(n:ℝ)| < r := by
    have hk : 1/r < (n:ℝ) := hK.trans_le (by exact_mod_cast le_of_max_le_right hn)
    rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ)),div_lt_iff₀ hn₀,mul_comm]
    exact (div_lt_iff₀ hr).mp hk
  have hs := serieInterior (c:=fun j => u.coef j n) hr hx hc
  rw [hv]
  simpa only [sumaMalla,Function.comp_def,div_pow,one_pow,← mul_div_assoc,mul_one] using
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end
end ReinasEstabilidad
