import ReinasDiscrepancia.SignosMeta

namespace ReinasDiscrepancia
open Finset
set_option maxHeartbeats 1000000

theorem sumaSignos : LeySumaSignos := by
  -- Cambiar una esquina fija empareja los patrones de paridad opuesta.
  let a : Esquina := (false,false)
  let cambia (T : Patron) := if a ∈ T then T.erase a else insert a T
  have inv (T : Patron) : cambia (cambia T) = T := by
    by_cases h : a ∈ T
    · simp [cambia,h,insert_erase h]
    · simp [cambia,h]
  have agrega (T : Patron) (h : a ∉ T) : signo (insert a T) = -signo T := by
    rw [signo,card_insert_of_not_mem h,pow_succ,mul_neg_one,signo]
  have opuesto (T : Patron) : signo T = -signo (cambia T) := by
    unfold cambia
    by_cases h : a ∈ T
    · rw [if_pos h]
      simpa only [insert_erase h] using agrega (T.erase a) (by simp)
    · rw [if_neg h,agrega T h,neg_neg]
  have hs : (∑ T, signo T) = ∑ T, -signo T := by
    refine sum_bij (fun T _ => cambia T) (fun _ _ => mem_univ _) ?_ ?_ (fun T _ => opuesto T)
    · intro T _ U _ h
      simpa only [inv] using congrArg cambia h
    · intro T _
      exact ⟨cambia T,mem_univ _,inv T⟩
  rw [sum_neg_distrib] at hs
  unfold LeySumaSignos
  linarith only [hs]

theorem cotaSignos : LeyCotaSignos := by
  intro valor centro
  have hs : (∑ T, signo T) = 0 := sumaSignos
  have resta : (∑ T, signo T * (valor T - centro)) = ∑ T, signo T * valor T := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,hs,zero_mul,sub_zero]
  rw [← resta]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
  intro T _
  rw [abs_mul,signo,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem trazaSignos : LeyTrazaSignos := by
  intro n t m D π z E valor centro w δ e r he hv hw hc
  have hm : 0 ≤ marginal D π t z := by
    unfold marginal errorPart
    apply sum_nonneg
    intro k _
    exact abs_nonneg _
  have hs := (cotaSignos valor centro).trans (sum_le_sum (fun T _ => hv T))
  have h16 : (univ : Finset Patron).card = 16 := by simp [Patron,Esquina]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h16] at hs
  push_cast at hs
  unfold comun at hc
  linarith only [(le_abs_self _).trans he, (le_abs_self _).trans hs, mul_nonneg hw hm, hc]

end ReinasDiscrepancia
