import ReinasOperador.EnunciadosInsercionLocal
import ReinasOperador.Restos

namespace ReinasOperador
open Finset

theorem insercionLocal : LeyInsercionLocal := by
  intro N J A s e hA hs hN hmax hr
  obtain ⟨F,c,R,hp,hR,he⟩ := hr
  calc
    _ ≤ ∑ a ∈ range N, (|residuo (F a) (c a) (gradoAux N J+1) (1/s)| +
         ∑ i ∈ range (costeMax N J-J), |R i a|) := by
      refine sum_le_sum (fun a ha => ?_)
      rw [he a (mem_range.mp ha)]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ 1 / s^(J+1) + 2 * mayorante A s (J+1) := by
      rw [sum_add_distrib, sum_comm (s := range N) (t := range (costeMax N J-J))]
      exact add_le_add (rectangulo hs hN hp J)
        ((sum_le_sum (fun i hi => hR i (mem_range.mp hi))).trans
          (exceso N J hA (lt_of_lt_of_le zero_lt_one hs) hmax))
    _ = _ := by unfold mayorante costeIns; ring

end ReinasOperador
