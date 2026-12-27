import ReinasOperador.EnunciadosRaiz
import ReinasOperador.Factorial
import ReinasExistencia.Diagonal

namespace ReinasOperador
open Finset ReinasGanancia ReinasExistencia ReinasAnaliticas

theorem logFondo : LeyLogFondo := by
  intro n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [valorFondo, Nat.sub_zero, mul_div_assoc,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hf (pow_pos hp _)).ne', Real.log_exp]

theorem cancelacionRaiz : LeyCancelacionRaiz := by
  intro P det L γ a B T J n hn hT
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj : parcial (junta a B) J n =
      parcial a J n + ∑ i ∈ range J, B (i+1) n := by
    unfold parcial
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [junta, add_div, mul_div_cancel_left₀ _ (pow_pos hp _).ne']
  have ht : (∑ i ∈ range J, T (i+1) n) = parcial (fun j _ => γ j) J n :=
    sum_congr rfl (fun i hi => hT i (mem_range.mp hi))
  rw [inicial, logFondo hn, hj, sum_range_succ', sum_sub_distrib, ht,
    principal, residuoStirling]
  ring

theorem raizOperador : LeyRaizOperador := by
  intro D P det L γ ℓ a B T hD hs hp J hJ
  obtain ⟨M,hM⟩ := hD J hJ
  obtain ⟨C,N,hC,hN⟩ := sumarError (hp J hJ) (hs J hJ)
  refine ⟨C,max M N,hC,?_⟩
  intro n hn hn'
  obtain ⟨he,hT⟩ := hM n ((le_max_left _ _).trans hn) hn'
  change |(D J n).p - ℓ n - parcial (junta a B) J n| ≤ C / (n:ℝ)^(J+1)
  rw [he, sub_right_comm, cancelacionRaiz P det L γ a B T J n hn' hT,
    add_sub_right_comm, sub_right_comm]
  exact hN n ((le_max_right _ _).trans hn) hn'

end ReinasOperador
