import ReinasPaso.AjusteMeta
import ReinasPaso.BorradoMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {e : Fin s} {v : Fin r → ℝ}
    {p : Fin s → ℝ} {ε : ℝ}

theorem linealiza (I : Finset (Fin s)) (a : Fin s → Finset (Fin r)) (e : Fin s)
    (p : Fin s → ℝ) (v : Fin r → ℝ) (h : equilibrioEn a I p (a e)ᶜ) :
    (∑ i ∈ I, p i * salto a e v i) = ∑ j ∈ (a e)ᶜ, v j := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ (a e)ᶜ, if j ∈ a i then p i * v j else 0 := by
      refine sum_congr rfl ?_
      intro i _
      rw [←sum_filter,salto,mul_sum]
      have hh : a i \ a e = ((a e)ᶜ).filter fun j => j ∈ a i := by
        ext j; simp [and_comm]
      rw [hh]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j hj
      rw [←sum_filter,←sum_mul,h j hj,one_mul]

theorem tangentes (x : ℝ) : x ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ Real.exp x * x := by
  refine ⟨by linarith [Real.add_one_le_exp x],?_⟩
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

theorem volumenPerdido (he : 0 ≤ ε) (h : Equilibra a e v p ε)
    (b : (∑ i ∈ retirados a e, p i * ((a i \ a e).card:ℝ)) ≤ 12) :
    (∑ i ∈ retirados a e, p i * salto a e v i) ≤ 12*ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right b he)
  rw [sum_mul]
  refine sum_le_sum ?_
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.1 i)
  have hi : ∀ j ∈ a i \ a e, v j ≤ ε := by
    intro j hj
    exact (le_abs_self _).trans (h.2.2.2.2.2.2 _ (mem_compl.mpr (mem_sdiff.mp hj).2))
  simpa only [salto,sum_const,nsmul_eq_mul] using sum_le_sum hi

theorem ajusteDesdeQuita (quita : LeyQuita) : LeyAjuste := by
  intro r s a e v p ε he h
  have hold := h
  obtain ⟨hp,ht,hn,hu,h0,h1,_⟩ := h
  have hq := quita hp ht hn hu (fun j _ => h0 j (mem_univ _))
  have hm := volumenPerdido he hold hq.2
  have hi := linealiza univ a e p v (fun j _ => h0 j (mem_univ _))
  have hf := linealiza (retirados a e)ᶜ a e (fun i => p i * Real.exp (salto a e v i)) v h1
  rw [←sum_add_sum_compl (retirados a e)] at hi
  have hlo : (∑ i ∈ (retirados a e)ᶜ, p i * salto a e v i) ≤
      ∑ i ∈ (retirados a e)ᶜ, p i * (Real.exp (salto a e v i) - 1) := by
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tangentes _).1 (hp i)
  have hhi : (∑ i ∈ (retirados a e)ᶜ, p i * (Real.exp (salto a e v i) - 1)) ≤
      ∑ i ∈ (retirados a e)ᶜ, (p i * Real.exp (salto a e v i)) * salto a e v i := by
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tangentes _).2 (hp i)
  unfold costeAjuste
  exact ⟨by linarith only [hm,hi,hlo], by linarith only [hhi,hf]⟩

theorem logRelativo {x : ℝ} (hx : 0 < x) (he : 0 ≤ ε) (hb : ε ≤ 1/2)
    (h : |x-1| ≤ ε) : |Real.log x| ≤ 2*ε := by
  have hl : 1/2 ≤ x := by linarith only [(abs_le.mp h).1,hb]
  have hi : x⁻¹ ≤ 2*ε+1 := by
    rw [inv_eq_one_div,div_le_iff₀ hx]
    linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hl he]
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hx],
    by linarith [(abs_le.mp h).2,Real.log_le_sub_one_of_pos hx]⟩

theorem atomoDesdeQuita (quita : LeyQuita) : LeyPasoAtomo := by
  intro ε q Δ he hb h
  obtain ⟨r,s,a,e,v,p,ha,hq,hp,hu,hr,hd⟩ := h
  have hk : (∑ i ∈ retirados a e, p i) = 4 - 3*p e :=
    (quita ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 (fun i _ => ha.2.2.2.2.1 i (mem_univ _))).1
  have hl := logRelativo (div_pos hp hq) he hb hr
  rw [Real.log_div hp.ne' hq.ne'] at hl
  have hc := ajusteDesdeQuita quita he ha
  refine ⟨hq,?_⟩
  rw [hd,hk]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1,hc.1],by linarith [(abs_le.mp hl).2,hc.2]⟩

end
end ReinasPaso
