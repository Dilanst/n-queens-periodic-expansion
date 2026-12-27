import ReinasNewton.RedFijaMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section
set_option maxHeartbeats 900000

theorem redFija (hs : LeySerieFija) : LeyRedFija := by
  intro F hf hg r
  obtain ⟨C,N,hC,hN,h⟩ := hs hf hg r
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let E := alto * Real.exp 1 * (C+1)
  have hE : 0 < E := mul_pos (mul_pos altoPos (Real.exp_pos _)) (by positivity)
  refine ⟨max N m,E,hN.trans (le_max_left _ _),hE,?_⟩
  intro ι β S s w e X Y d M L A hL hA hx ht hw f g U V q hq
  let Z : ∀ n, ℕ → Indice n → ℝ := fun n _ i => Y n 0 i + ramaFija (Y n) r i
  have hr : RedAcotada S s w f g d q (max M (max N m)) L A (max 1 (alto+E)) E := by
    apply redPorCasillas (X:=X) (Y:=Z) (k:=0) s e hL hA hE ht hw
    intro n hn hp
    obtain ⟨ha,hb,hc⟩ := hx n (le_of_max_le_left hn) hp
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_of_max_le_right hn)
    refine ⟨ha,?_⟩
    intro i j
    let u : Indice n := .inl (i,j)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp
    have hgap : |Z n 0 u - levanta (X n) u| ≤ C/(n:ℝ)^(2*(r+1)) := by
      rw [abs_sub_comm,show levanta (X n) u - Z n 0 u =
        (levanta (X n) u - Y n 0 u) - ramaFija (Y n) r u by unfold Z; ring]
      exact h n h₁ (Y n) hc (X n) ha hb u
    have hsml : C/(n:ℝ)^(2*(r+1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine hm.le.trans ((show (m:ℝ) ≤ n by exact_mod_cast h₂).trans ?_)
      simpa only [pow_one] using pow_le_pow_right₀ hn' (show 1 ≤ 2*(r+1) by omega)
    have hlog : |Z n 0 u - levanta (X n) u| ≤ (C+1)/(n:ℝ)^(q+1) :=
      hgap.trans ((div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ hn' (show q+1 ≤ 2*(r+1) by omega))).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
    refine (amplio (bandaLevanta ha u) hlog (hgap.trans hsml)).trans_eq ?_
    rw [← mul_div_assoc,div_pow,one_pow,mul_one_div]
  exact ⟨hr,redEquivalente F hr⟩

theorem redPrimerPaso (hs : LeySerieFija) (hi : LeyInicioFijo) : LeyRedPrimerPaso := by
  intro F hf hg
  have he : (fun (n : ℕ) (Y : ℕ → Indice n → ℝ) => pesoFijo Y 1) =
      (fun (n : ℕ) (Y : ℕ → Indice n → ℝ) => aprox Y 1) := by
    funext n Y i j
    have hn := Nat.zero_lt_of_lt i.isLt
    simp only [pesoFijo,hi hn Y,Pi.sub_apply,add_sub_cancel,aprox]
  rw [← he]
  exact redFija hs hf hg 1

end
end ReinasNewton
