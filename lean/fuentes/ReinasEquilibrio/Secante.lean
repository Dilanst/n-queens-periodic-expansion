import ReinasEquilibrio.SaltosMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

theorem bajoPos : 0 < bajo := Real.exp_pos _
theorem altoPos : 0 < alto := Real.exp_pos _

theorem rangoZ {x : Tabla n} (hx : Exacta x) (i j : Fin n) :
    z x i j ∈ Set.Icc (-26000:ℝ) 26000 := by
  obtain ⟨u,v⟩ := hx.caja.1 i
  obtain ⟨w,y⟩ := hx.caja.2.1 j
  obtain ⟨s,t⟩ := hx.caja.2.2.1 (idD i j)
  obtain ⟨a,b⟩ := hx.caja.2.2.2 (idA i j)
  unfold z
  constructor <;> linarith

theorem intervaloExp {a b : ℝ} (ha : a ∈ Set.Icc (-26000:ℝ) 26000)
    (hb : b ∈ Set.Icc (-26000:ℝ) 26000) (h : a < b) :
    ∃ c : ℝ, bajo ≤ c ∧ c ≤ alto ∧ Real.exp b - Real.exp a = c*(b-a) := by
  have ht := sub_pos.mpr h
  have l := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add,sub_add_cancel] at l u
  refine ⟨(Real.exp b - Real.exp a)/(b-a),?_,?_,(div_mul_cancel₀ _ ht.ne').symm⟩
  · apply (Real.exp_le_exp.mpr ha.1).trans
    apply (le_div_iff₀ ht).mpr
    linarith only [l]
  · apply le_trans _ (Real.exp_le_exp.mpr hb.2)
    apply (div_le_iff₀ ht).mpr
    linarith only [u]

theorem teoremaSecante {a b : ℝ} (ha : a ∈ Set.Icc (-26000:ℝ) 26000)
    (hb : b ∈ Set.Icc (-26000:ℝ) 26000) :
    ∃ c : ℝ, bajo ≤ c ∧ c ≤ alto ∧ Real.exp b - Real.exp a = c*(b-a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact intervaloExp ha hb h
  · exact ⟨bajo,le_rfl,Real.exp_le_exp.mpr (by norm_num),by ring⟩
  · obtain ⟨c,l,u,hc⟩ := intervaloExp hb ha h
    exact ⟨c,l,u,by linarith only [hc]⟩

end
end ReinasEquilibrio
