import ReinasEquilibrio.Secante
import ReinasEquilibrio.Traslado
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

theorem descompone (x : Tabla n) (t : Sitios n) :
    z x (despues t.1) t.2 - z x (antes t.1) t.2 =
      salto x.r t.1 + salto x.d (bajaD t) + salto x.a (bajaA t) := by
  unfold z salto
  rw [mueveD.de t,mueveD.iz t,mueveA.de t,mueveA.iz t]
  ring

theorem pendiente {x : Tabla n} (hx : Exacta x) :
    ∃ b : Sitios n → ℝ, ∀ t, bajo ≤ b t ∧ b t ≤ alto ∧
    troca x t = b t*(salto x.r t.1 + salto x.d (bajaD t) + salto x.a (bajaA t)) := by
  choose b hb using fun t : Sitios n =>
    teoremaSecante (rangoZ hx (antes t.1) t.2) (rangoZ hx (despues t.1) t.2)
  refine ⟨b,fun t => ⟨(hb t).1,(hb t).2.1,?_⟩⟩
  rw [← descompone]
  exact (hb t).2.2

theorem monotonia {x : Tabla n} (hx : Exacta x) :
    0 ≤ ∑ t : Sitios n, troca x t *
      (salto x.r t.1 + salto x.d (bajaD t) + salto x.a (bajaA t)) := by
  obtain ⟨b,hb⟩ := pendiente hx
  apply sum_nonneg
  intro t _
  rw [(hb t).2.2,mul_assoc,← sq]
  exact mul_nonneg (bajoPos.le.trans (hb t).1) (sq_nonneg _)

theorem fijoColumna {x : Tabla n} (hx : Exacta x) :
    ∑ t : Sitios n, troca x t * salto x.r t.1 = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  simp only [troca,← sum_mul,sum_sub_distrib,hx.r,sub_self,zero_mul]
end
end ReinasEquilibrio
