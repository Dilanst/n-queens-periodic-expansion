import ReinasPaso.PuenteMeta
import ReinasPaso.Peso
import ReinasPaso.Flujo
import ReinasPaso.Parada
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t : ℕ} {D : Datos n} {π : OrdenFila n} {q A : ProbFila n}
    {B C : ℝ} {a : Historia n}

theorem vuelveLegal (h : ParcialLegal π a.1 a.2) (ht : t ≤ a.1) :
    ParcialLegal π t (restringe π t a.2) := by
  refine ⟨restringeDos π le_rfl _,?_⟩
  intro i hi j hj hij
  simp only [restringe,if_pos hi,if_pos hj]
  exact h.2 _ (filasIncluidas π ht hi) _ (filasIncluidas π ht hj) hij

theorem porPaso (hb : Bethe D π q A B C) (ha : a ∈ tramoReal π (D.F π) D.T)
    (ht : t < a.1) :
    0 < camino π q a t ∧
    |A (t+1) (pref π a (t+1)).2 - A t (pref π a t).2 - Real.log (camino π q a t)| ≤ C/(n:ℝ) := by
  obtain ⟨hk,hl,hs,_⟩ := memTramo.mp ha
  have h0 : sinSalida π (D.F π) t (restringe π t a.2) := by
    intro j hj
    rw [restringeDos π hj.le]
    exact hs j (hj.trans ht)
  have hy : restringe π (t+1) a.2 ∈ sigueHijos π t (restringe π t a.2) :=
    mem_filter.mpr ⟨memPleno.mpr (vuelveLegal hl ht), restringeDos π t.le_succ _⟩
  exact (hb.1 _ (ht.trans_le hk) _ (vuelveLegal hl ht.le) h0 (hs _ ht)).2 _ hy

theorem pesoDeSalida (hn : 0 < n) (hT : D.T ≤ n) (hc : 0 ≤ C)
    (hb : Bethe D π q A B C) (ha : a ∈ tramoReal π (D.F π) D.T) :
    0 < probRuta π q a ∧ Real.exp (-(B+C)) ≤ W D π q a ∧ W D π q a ≤ Real.exp (B+C) := by
  have hp : 0 < probRuta π q a :=
    prod_pos fun _ ht => (porPaso hb ha (mem_range.mp ht)).1
  have hK : pref π a a.1 = a := Prod.ext rfl (memTramo.mp ha).2.1.1
  have h0 : pot D π (pref π a 0) = D.p := by rfl
  have hbound := hb.2 a ha
  have he := pesoTel (q := camino π q a) (P := fun j => pot D π (pref π a j))
    (A := fun j => A j (pref π a j).2) (B := B) hn ((memTramo.mp ha).1.trans hT) hc
    (by dsimp only; rw [hK,h0]; exact hbound) (fun _ ht => porPaso hb ha ht)
  dsimp only at he
  rw [hK,h0] at he
  exact ⟨hp,(le_div_iff₀ hp).2 he.1,(div_le_iff₀ hp).2 he.2⟩

theorem porOrden : LeyPorOrden := by
  intro n D π q A B C hn hT hc hb
  have hp := fun a (ha : a ∈ tramoReal π (D.F π) D.T) => pesoDeSalida hn hT hc hb ha
  refine ⟨flujoParado π (D.F π) D.T q (fun t ht z hz hs hf => (hb.1 t ht z hz hs hf).1),hp,?_⟩
  rw [particion (tramoReal π (D.F π) D.T) (recorrido D π).π (recorrido D π).cubre,sum_mul]
  refine sum_congr rfl ?_
  intro a ha
  have hm := (hp a ha).1
  rw [porMascara ha,W,Y,mul_div_cancel₀ _ hm.ne']
  rw [mul_left_comm (Real.exp _) (residualDe _ _),←Real.exp_add]
  congr 2
  ring

theorem cambiaMala : LeyMala := by
  intro n D q A B C hn hT hc hb
  rw [rara,masaMala,←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro π _
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  by_cases hg : bueno D π a
  · simp [hg]
  simp only [if_neg hg]
  have h := pesoDeSalida hn hT hc (hb π) ha
  exact (div_le_iff₀ h.1).mp h.2.2

end
end ReinasPaso
