import ReinasOperador.EnunciadosTablero
import ReinasOperador.Malla
import ReinasOperador.Campo

namespace ReinasOperador
open ReinasTaylor ReinasGanancia Finset
open scoped Matrix

theorem filasPaso : LeyFilasPaso := by
  intro ι _ _ H F h a hh ht ha hem i
  have hsub : pasoInv h F - pasoInv h H = h • (F-H) := by
    simp only [pasoInv,add_sub_add_left_eq_sub,smul_sub]
  rw [hsub]
  calc
    _ ≤ ∑ _j : ι, h * (a*h^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hem i j) hh.le
    _ = ((Fintype.card ι:ℝ) * h)*(a*h^2) := by
      rw [Finset.sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    _ ≤ 6*(a*h^2) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem cercania : LeyCercania := by
  intro ι _ _ H F G h a e p hh h1 ha he hf hg hp
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact (hf i j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (by positivity))
  · intro i j
    rcases hp with hp|rfl
    · have hpow : h^(p+1) ≤ h^2 := pow_le_pow_of_le_one hh.le h1 (by omega)
      rw [show G-H=(F-H)-(F-G) by abel,Matrix.sub_apply]
      exact (abs_sub _ _).trans ((add_le_add (hf i j)
        ((hg i j).trans (mul_le_mul_of_nonneg_left hpow he))).trans (by rw [add_mul]))
    · simp only [sub_self, Matrix.zero_apply, abs_zero]; positivity
  · intro i j
    rw [pasoInv,pasoInv,add_sub_add_left_eq_sub,← smul_sub,Matrix.smul_apply,
      smul_eq_mul,abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (hg i j) hh.le).trans (by rw [pow_succ h (p+1)]; linarith)

theorem transferir : LeyTransferir := by
  intro ι _ _ H J F G h T C a e p hm h1 ha he ht hf hg hp
  obtain ⟨h0,h2,h3⟩ := cercania hm.positivo h1 ha he hf hg hp
  have ff := filasPaso hm.positivo hm.tam (add_nonneg ha he) h0
  have gg := filasPaso hm.positivo hm.tam (add_nonneg ha he) h2
  exact aproximacionCampo hm (by positivity) ff gg ht p e h3

theorem reglaFisica : LeyReglaFisica := by
  intro E _ _ _ P c K R δ hp hd
  obtain ⟨N,M,he,hc,hq,hk,hM,hm⟩ := mallaFisica hp hd
  refine ⟨N,M,he,hc,hq,hk,hM,?_⟩
  intro T C
  suffices gen : ∀ a e : ℝ, 0 ≤ a → 0 ≤ e → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
      let H := muestraInv (lineaFis (hn:=hn)) (Hfis P)
      let J := muestraInv (lineaFis (hn:=hn)) N.J
      let h := 1/(n:ℝ)
      ∀ (F G : Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) (p : ℕ),
       Entradas (F-H) (a*h^2) → Entradas (F-G) (e*h^(p+1)) → (1 ≤ p ∨ G = H) →
       Conclusion J F G h T C a e p by
    refine ⟨?_,gen⟩
    obtain ⟨n₀,hh⟩ := gen 0 0 le_rfl le_rfl
    refine ⟨n₀,?_⟩
    intro n hn hpos p
    let H := muestraInv (lineaFis (hn:=hpos)) (Hfis P)
    exact hh n hn hpos H H p (by intro i j; simp [H]) (by intro i j; simp) (.inr rfl)
  intro a e ha he'
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (12*costeT T C (6*(a+e)))
  refine ⟨n₀,?_⟩
  intro n hn hp' H J h F G p hf hg hpg
  have hreal : (1:ℝ) ≤ n := by exact_mod_cast hp'
  have step : h ≤ 1 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by simpa)
  have small : 6*costeT T C (6*(a+e))*h ≤ 1/2 := by
    have hbig : (n₀:ℝ) ≤ n := by exact_mod_cast hn
    unfold h
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < (n:ℝ))]
    linarith
  have sample := hm n hp'
  rw [he] at sample
  exact transferir sample step ha he' small hf hg hpg

end ReinasOperador
