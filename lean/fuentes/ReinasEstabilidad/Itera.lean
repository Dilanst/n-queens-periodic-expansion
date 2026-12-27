import ReinasEstabilidad.IteraMeta

namespace ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1200000

theorem iniciaItera (hp : LeyProyeccion) : LeyIniciaItera := by
  intro ι _ V w b y hw
  let paso (v : ι → ℝ) := Classical.choose (hp V w b v hw).exists
  let Y : ℕ → ι → ℝ := Nat.rec (motive := fun _ => ι → ℝ) y (fun _ v => paso v)
  exact ⟨Y,rfl,fun k => Classical.choose_spec (hp V w b (Y k) hw).exists⟩

theorem umbralItera (E : ℝ) (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, E/(n:ℝ)^(k+2) ≤ 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt E
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have h2 : (m:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have h3 := pow_le_pow_right₀ h1 (show 1 ≤ k+2 by omega)
  rw [pow_one] at h3
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (h1.trans h3)), one_mul]
  exact hm.le.trans (h2.trans h3)

/-- El paso produce realmente el exponente 2k+3. Para mantener el índice
lineal se conserva k+3, ya que n es al menos uno. -/
theorem potenciaItera {C E : ℝ} (hc : 0 < C) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    C*(n:ℝ)*(E/(n:ℝ)^(k+2))^2 ≤ C*E^2/(n:ℝ)^(k+1+2) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  rw [div_pow, ← mul_div_assoc, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (C*E^2) * (n:ℝ)^(k+1+2+1) := by rw [pow_succ _ (k+1+2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)

theorem iteraExplicita (hn : LeyNewton) : LeyIteraExplicita := by
  intro L U hl hu
  obtain ⟨C,hc,paso⟩ := hn hl hu
  refine ⟨C,hc,?_⟩
  intro A ha k
  induction k with
  | zero =>
    obtain ⟨m,hm,hmm⟩ := umbralItera A 0
    refine ⟨ha,m,hm,hmm,?_⟩
    intro ι _ V w b x n Y h _ _ _ _ _ h0 i
    exact ⟨h0 i,(h0 i).trans (hmm n h)⟩
  | succ k ih =>
    obtain ⟨he,m,hm,hmm,ih⟩ := ih
    obtain ⟨r,_,hrr⟩ := umbralItera (coefItera C A (k+1)) (k+1)
    have he' : 0 < coefItera C A (k+1) := mul_pos hc (pow_pos he 2)
    refine ⟨he',max m r,hm.trans (le_max_left _ _),fun n h => hrr n (le_of_max_le_right h),?_⟩
    intro ι _ V w b x n Y h hw hsum hx hx' hy h0 i
    have hm' : m ≤ n := le_of_max_le_left h
    have hn' : 1 ≤ n := hm.trans hm'
    have hi := ih hm' hw hsum hx hx' hy h0
    have he0 : 0 ≤ coefItera C A k/(n:ℝ)^(k+2) := by positivity
    have hp := paso (by omega : 0 < n) hw hsum hx hx' he0 (hmm n hm')
      (fun j => (hi j).1) (hy k) i
    have hnext := hp.trans (potenciaItera hc hn' k)
    exact ⟨hnext,hnext.trans (hrr n (le_of_max_le_right h))⟩

theorem itera (hn : LeyNewton) : LeyItera := by
  intro L U A hl hu ha k
  obtain ⟨C,_,h⟩ := iteraExplicita hn hl hu
  obtain ⟨he,N,hN,_,hk⟩ := h ha k
  exact ⟨coefItera C A k,he,N,hN,hk⟩

end
end ReinasEstabilidad
