import ReinasTerna
import ReinasRetorno.Cociente

/-! La variación del logaritmo del factor factorial al borrar una
casilla más depende sólo del cardinal de la cara anterior. -/
namespace ReinasRetorno.Peldano
open Finset ReinasInserta
open scoped Classical
set_option maxHeartbeats 1800000

theorem salto {s m : ℕ} (hm : m < s) :
    Real.log (Cociente.razon s (s - (m + 1))) - Real.log (Cociente.razon s (s - m)) =
      Real.log ((s : ℝ) / ((s : ℝ) - (m : ℝ))) := by
  let k := s - (m + 1)
  have hsk : s - m = k + 1 := by unfold k; omega
  have hs : 0 < (s : ℝ) := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsf : 0 < (s.factorial : ℝ) := by positivity
  have hp : 0 < Cociente.razon s (k + 1) := by unfold Cociente.razon; positivity
  have he : Cociente.razon s k = (s : ℝ) / ((k + 1 : ℕ) : ℝ) *
      Cociente.razon s (k + 1) := by
    unfold Cociente.razon
    rw [show s - k = s - (k + 1) + 1 by omega,pow_succ,Nat.factorial_succ,Nat.cast_mul]
    field_simp <;> ring
  rw [← Nat.cast_sub hm.le,hsk]
  change Real.log (Cociente.razon s k) - Real.log (Cociente.razon s (k + 1)) = _
  rw [he,Real.log_mul (div_pos hs hk).ne' hp.ne',add_sub_cancel_right]

/-- Las caras de T con y sin x aportan el cociente s / (s - |U|).
La resta en el denominador se hace en los reales. -/
theorem baja {κ : Type} [DecidableEq κ] {T : Finset κ} {x : κ} {s : ℕ}
    (hx : x ∉ T) (hs : T.card < s) :
    diferenciaActiva (fun U => Real.log (Cociente.razon s (s - U.card))) (insert x T) =
      diferenciaActiva (fun U => Real.log ((s : ℝ) / ((s : ℝ) - (U.card : ℝ)))) T := by
  have hd := ReinasRamas.Perdidas.diferenciaInserta hx
    (fun U => Real.log (Cociente.razon s (s - U.card)))
  rw [Subsingleton.elim (α := DecidableEq κ)
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq κ)] at hd
  rw [hd]
  refine sum_congr rfl fun U hU => ?_
  have hu := mem_powerset.mp hU
  have hn : x ∉ U := fun h => hx (hu h)
  refine congrArg (fun y => (-1 : ℝ) ^ (T.card - U.card) * y) ?_
  change Real.log (Cociente.razon s (s - (insert x U).card)) -
    Real.log (Cociente.razon s (s - U.card)) = _
  rw [card_insert_of_not_mem hn]
  exact salto ((card_le_card hu).trans_lt hs)

end ReinasRetorno.Peldano
