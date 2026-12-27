import ReinasTrayecto.TestigoMeta

namespace ReinasTrayecto
open ReinasPaso ReinasEstabilidad Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem colaTestigo : LeyColaTestigo := by
  intro n D q A c hV hp
  obtain ⟨V,hraiz,hfin,hdesc⟩ := hV
  let peso (π : OrdenFila n) (a : Historia n) := probRuta π (q π) a * V π a
  let total (π : OrdenFila n) (t : ℕ) := ∑ a ∈ tramoReal π (D.F π) t, peso π a
  have paso (t : ℕ) (ht : t < D.T) : (∑ π, total π (t+1)) ≤ ∑ π, total π t := by
    let cambio (π : OrdenFila n) (a : Historia n) :=
      (∑ y ∈ hijosReales π (D.F π) t a, peso π y) - peso π a
    have porOrden (π : OrdenFila n) : total π (t+1) - total π t =
        ∑ z : Posicion n, ∑ a ∈ (tramoReal π (D.F π) t).filter (fun a => a.2 = z),
          cambio π a := by
      have hprev := (salida π (D.F π) D.T).2.2.1 t
      rw [Finset.sum_fiberwise _ (fun a : Historia n => a.2) (cambio π)]
      unfold cambio
      rw [sum_sub_distrib]
      exact congrArg (fun x : ℝ => x - total π t)
        (sum_fiberwise_of_maps_to hprev (peso π)).symm
    rw [←sub_nonpos,←sum_sub_distrib]
    simp_rw [porOrden]
    rw [sum_comm]
    exact sum_nonpos fun z _ => hdesc t ht z
  have cota (k : ℕ) (hk : k ≤ D.T) :
      (∑ π, total π k) ≤ ∑ _π : OrdenFila n, A := by
    induction k with
    | zero =>
      refine sum_le_sum fun π _ => ?_
      have h0 := (salida π (D.F π) D.T).2.2.2
      simpa [total,h0,peso,probRuta] using hraiz π
    | succ t ih => exact (paso t hk).trans (ih (Nat.le_of_succ_le hk))
  have hcard : (0:ℝ) < Fintype.card (OrdenFila n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (OrdenFila n))
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    masaMala,div_mul_eq_mul_div,div_le_iff₀ hcard,sum_mul]
  refine le_trans ?_ ((cota D.T le_rfl).trans ?_)
  · refine sum_le_sum fun π _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    have h := mul_le_mul_of_nonneg_left (hfin π a ha) (hp π a ha)
    by_cases hb : bueno D π a <;> simpa [peso,hb] using h
  · simp [mul_comm]

end
end ReinasTrayecto
