import ReinasPaso.FlujoMeta
import ReinasPaso.Historia

namespace ReinasPaso
open ReinasEstabilidad Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n t : ℕ} {π : OrdenFila n} {F : Freno n} {a : Historia n}

/-- Cada hijo activo conserva todos los factores anteriores al último paso. -/
theorem probRutaHijo (q : ProbFila n) (ht : a.1 = t) {y : Posicion n}
    (hy : y ∈ sigueHijos π t a.2) :
    probRuta π q (t+1,y) = probRuta π q a * q t y := by
  obtain ⟨hl,he⟩ := mem_filter.mp hy
  have h := (memPleno.mp hl).1
  change (∏ j ∈ range (t+1), q j (restringe π (j+1) y)) =
    (∏ j ∈ range a.1, q j (restringe π (j+1) a.2)) * q t y
  rw [ht,prod_range_succ,h]
  apply congrArg (fun x => x * q t y)
  refine prod_congr rfl ?_
  intro j hj
  rw [← he,restringeDos π (Nat.succ_le_of_lt (mem_range.mp hj))]

theorem conservaHijos (q : ProbFila n) (ha : a ∈ tramoReal π F t)
    (hq : ∀ z : Posicion n, ParcialLegal π t z → sinSalida π F t z → ¬ F t z →
      (∑ y ∈ sigueHijos π t z, q t y) = 1) :
    (∑ b ∈ hijosReales π F t a, probRuta π q b) = probRuta π q a := by
  obtain ⟨hf,hs⟩ := bifurca π F t a ha
  by_cases hp : F a.1 a.2
  · rw [hf hp,sum_singleton]
  obtain ⟨ht,he⟩ := hs hp
  obtain ⟨_,hl,hb,_⟩ := memTramo.mp ha
  rw [ht] at hp hl hb
  rw [he,sum_image]
  · calc
      _ = ∑ y ∈ sigueHijos π t a.2, probRuta π q a * q t y :=
        sum_congr rfl fun _ hy => probRutaHijo q ht hy
      _ = probRuta π q a := by rw [← mul_sum,hq a.2 hl hb hp,mul_one]
  · intro x _ y _ h
    exact congrArg Prod.snd h

theorem flujoParado : LeyFlujoParado := by
  intro n π F T q hq
  obtain ⟨_,_,hprev,h0⟩ := salida π F T
  have conserva (k : ℕ) (hk : k ≤ T) : (∑ a ∈ tramoReal π F k, probRuta π q a) = 1 := by
    induction k with
    | zero => simp [h0,probRuta]
    | succ t ih =>
      rw [← sum_fiberwise_of_maps_to (hprev t) (probRuta π q)]
      refine Eq.trans ?_ (ih (Nat.le_of_succ_le hk))
      exact sum_congr rfl fun _ ha => conservaHijos q ha (hq t hk)
  exact conserva T le_rfl

end
end ReinasPaso
