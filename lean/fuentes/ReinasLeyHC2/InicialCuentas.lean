import ReinasLeyHC2.InicialMeta
namespace ReinasLeyHC2
open ReinasDiscrepancia ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad
  ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n p : ℕ}

theorem recuentoCentros {a b : ℝ} (hn : 0 < n) (hb : b ≤ 1) :
    (centrosInicial n a b).card = ⌈b*n-1/2⌉₊ - ⌈a*n-1/2⌉₊ := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hm (i : Fin n) : i ∈ centrosInicial n a b ↔
      i.val ∈ Ico ⌈a*n-1/2⌉₊ ⌈b*n-1/2⌉₊ := by
    simp only [centrosInicial, mem_filter, mem_univ, true_and, mem_Ico, Nat.ceil_le,
      Nat.lt_ceil, le_div_iff₀ hp, div_lt_iff₀ hp, sub_le_iff_le_add, lt_sub_iff_add_lt]
  have htop : ⌈b*n-1/2⌉₊ ≤ n := by
    apply Nat.ceil_le.mpr
    linarith only [mul_le_mul_of_nonneg_right hb hp.le]
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ => i.val) (fun i hi => (hm i).mp hi) ?_ ?_
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro i hi
    let j : Fin n := ⟨i,lt_of_lt_of_le (mem_Ico.mp hi).2 htop⟩
    exact ⟨j,(hm j).mpr hi,rfl⟩

theorem extremoCentro {x : ℝ} (hx : 0 ≤ x) :
    |(⌈x - 1/2⌉₊:ℝ) - x| ≤ 1/2 := by
  have h := Nat.le_ceil (x - 1/2)
  refine abs_le.mpr ⟨by linarith,?_⟩
  by_cases he : 0 ≤ x - 1/2
  · linarith [Nat.ceil_lt_add_one he]
  · have h0 : ⌈x-1/2⌉₊ = 0 :=
      Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by simpa using (not_le.mp he).le))
    rw [h0, Nat.cast_zero]
    linarith

theorem tramoInicial : LeyTramoInicial := by
  intro n m L hn h
  obtain ⟨a,b,ha,hab,hb,rfl,rfl⟩ := h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · have hx : ⌈a*n-1/2⌉₊ ≤ ⌈b*n-1/2⌉₊ :=
      Nat.ceil_mono (sub_le_sub_right (mul_le_mul_of_nonneg_right hab hp.le) _)
    rw [recuentoCentros hn hb, Nat.cast_sub hx, div_sub' hp.ne', abs_div,
      abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    have ha' := abs_le.mp (extremoCentro (mul_nonneg ha hp.le))
    have hb' := abs_le.mp (extremoCentro (mul_nonneg (ha.trans hab) hp.le))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonneg (by positivity), div_le_one hp]
    exact_mod_cast (show (centrosInicial n a b).card ≤ n by
      simpa using (card_le_univ (centrosInicial n a b)))
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith

theorem histogramaInicial : LeyHistogramaInicial := by
  intro n D u
  let P := fun i => indiceInicial univ D.esquina i
  let Q := (P (u.1 false) ×ˢ P (u.1 true)) ×ˢ (P (u.2 false) ×ˢ P (u.2 true))
  have hc : (indiceInicial univ (caja D) u).card = Q.card := by
    refine card_bij'
      (fun x _ => ((x.1 false,x.1 true),(x.2 false,x.2 true)))
      (fun y _ => ((fun b => if b then y.1.2 else y.1.1),
                   (fun b => if b then y.2.2 else y.2.1))) ?_ ?_ ?_ ?_
    · intro x hx
      have he := (mem_filter.mp hx).2
      subst u
      simp [Q,P,indiceInicial,caja]
    · intro y hy
      simp [Q,P,indiceInicial] at hy
      refine mem_filter.mpr ⟨mem_univ _,Prod.ext ?_ ?_⟩
      · funext b
        cases b
        · exact hy.1.1
        · exact hy.1.2
      · funext b
        cases b
        · exact hy.2.1
        · exact hy.2.2
    · intro x _
      refine Prod.ext ?_ ?_ <;> funext b <;> cases b <;> rfl
    · intro y _
      rfl
  change ((indiceInicial univ (caja D) u).card:ℝ)/↑(n^4:ℕ) =
    productoInicial (fun k => ((P k).card:ℝ)/n) u
  rw [hc]
  unfold Q productoInicial
  simp only [card_product, Nat.cast_mul, Nat.cast_pow, div_mul_div_comm]
  ring
end
end ReinasLeyHC2
