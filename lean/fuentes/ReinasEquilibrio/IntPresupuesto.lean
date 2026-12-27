import ReinasEquilibrio.IntMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {x : Tabla n}

theorem intInyD (i : Fin n) : Function.Injective (idD i) := by
  intro j k h
  have hh := congrArg Fin.val h
  simp only [idD] at hh
  exact Fin.ext (by omega)

theorem intInyA (i : Fin n) : Function.Injective (idA i) := by
  intro j k h
  have hh := congrArg Fin.val h
  simp only [idA] at hh
  exact Fin.ext (by omega)

theorem intInyDc (j : Fin n) : Function.Injective (fun i => idD i j) := by
  intro i k h
  have hh := congrArg Fin.val h
  simp only [idD] at hh
  exact Fin.ext (by omega)

theorem intInyAc (j : Fin n) : Function.Injective (fun i => idA i j) := by
  intro i k h
  have hh := congrArg Fin.val h
  simp only [idA] at hh
  exact Fin.ext (by omega)

/-- Una línea axial recorre un subconjunto sin repetir de las oblicuas.
Cada logaritmo oblicuo es no positivo. -/
theorem intLinea {v : Fin (2*n) → ℝ} (hv : ∀ k, v k ≤ 0)
    {F : Fin n → Fin (2*n)} (hf : Function.Injective F) :
    (∑ k, v k) ≤ ∑ i, v (F i) := by
  have h : (∑ k ∈ univ.image F, -v k) ≤ ∑ k, -v k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => neg_nonneg.mpr (hv k))
  rw [sum_image hf.injOn,sum_neg_distrib,sum_neg_distrib] at h
  exact neg_le_neg_iff.mp h

theorem intMasa {v : Fin (2*n) → ℝ} (hv : ∀ k, v k ≤ 0)
    {F : Fin n → Fin n → Fin (2*n)} (hf : ∀ i, Function.Injective (F i)) :
    (n:ℝ)*(∑ k, v k) ≤ ∑ i, ∑ j, v (F i j) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => intLinea hv (hf i)))

theorem intCotaCosto (hx : Minimo x) :
    -5*(n:ℝ)^2 ≤ (n:ℝ)*((∑ i, x.r i) + ∑ j, x.c j) ∧
    (∑ i, ∑ j, x.d (idD i j)) - (n:ℝ)*(∑ k, x.d k) +
    ((∑ i, ∑ j, x.a (idA i j)) - (n:ℝ)*(∑ k, x.a k)) ≤ 4*(n:ℝ)^2 := by
  have h := hx.coste
  unfold costo at h
  have h0 : 0 ≤ (n:ℝ)*((∑ k, Real.exp (x.d k)) + ∑ k, Real.exp (x.a k)) :=
    mul_nonneg (by positivity) (add_nonneg
      (sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      (sum_nonneg (fun _ _ => (Real.exp_pos _).le)))
  constructor
  · have h1 : 0 ≤ ∑ i, ∑ j, p x i j :=
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    have h2 : (n:ℝ)*((∑ k, x.d k) + ∑ k, x.a k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos
        (sum_nonpos (fun k _ => (hx.caja.2.2.1 k).2))
        (sum_nonpos (fun k _ => (hx.caja.2.2.2 k).2)))
    linarith only [h,h0,h1,h2]
  · have h1 : (∑ i, ∑ j, (z x i j + 1)) ≤ ∑ i, ∑ j, p x i j :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => Real.add_one_le_exp (z x i j)))
    simp only [z,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h1
    linarith only [h,h0,h1]

theorem intPresupuesto : LeyPresupuesto := by
  intro geo n hn x hx
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h,h'⟩ := intCotaCosto hx
  have hD := intMasa (v:=x.d) (fun k => (hx.caja.2.2.1 k).2) intInyD
  have hA := intMasa (v:=x.a) (fun k => (hx.caja.2.2.2 k).2) intInyA
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hn0
    linarith only [h]
  · have hB := geo hn idD (Or.inl rfl) (fun k => -x.d k)
      (fun k => neg_nonneg.mpr (hx.caja.2.2.1 k).2)
      (fun k => by simpa only [neg_neg] using neg_le_neg (hx.caja.2.2.1 k).1)
      (by simp only [sum_neg_distrib]; linarith only [h',hA])
    rw [sum_neg_distrib] at hB
    linarith only [hB]
  · have hB := geo hn idA (Or.inr rfl) (fun k => -x.a k)
      (fun k => neg_nonneg.mpr (hx.caja.2.2.2 k).2)
      (fun k => by simpa only [neg_neg] using neg_le_neg (hx.caja.2.2.2 k).1)
      (by simp only [sum_neg_distrib]; linarith only [h',hD])
    rw [sum_neg_distrib] at hB
    linarith only [hB]

theorem intExpMedio {y : ℝ} (hy : y ≤ -1) : Real.exp y ≤ 1/2 := by
  rw [← neg_neg y,Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith only [hy] :
    (2:ℝ) ≤ -y+1) (Real.add_one_le_exp _))

theorem intLineaFibra {F : Fin n → Fin (2*n)} {g : Fin n → ℝ} (hi : Function.Injective F)
    (k : Fin (2*n)) (hg : ∀ j, F j = k → g j ≤ 1/2) :
    (∑ j, if F j = k then g j else 0) ≤ 1/2 := by
  by_cases h : ∃ j, F j = k
  · obtain ⟨j,hj⟩ := h
    rw [← hj,sum_eq_single j]
    · simpa using hg j hj
    · intro i _ hij
      exact if_neg (fun h' => hij (hi h'))
    · intro h'
      exact False.elim (h' (mem_univ _))
  · push_neg at h
    simp [h]

theorem intOblicua {F : Fin n → Fin n → Fin (2*n)}
    (hi : ∀ i, Function.Injective (F i)) {k : Fin (2*n)} {v : ℝ}
    (hk : Kkt (-9000) 0 v (fibra x F k + (n:ℝ)*Real.exp v) n)
    (hz : ∀ i j, F i j = k → z x i j ≤ 8000 + v) :
    fibra x F k + (n:ℝ)*Real.exp v = n := by
  apply le_antisymm
  · by_cases h : -9000 < v
    · exact hk.1 h
    · have hs : fibra x F k ≤ ∑ _ : Fin n, (1:ℝ)/2 := by
        apply sum_le_sum
        intro i _
        exact intLineaFibra (hi i) k (fun j hj => intExpMedio (by linarith only [h,hz i j hj]))
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
      have he := mul_le_mul_of_nonneg_left (intExpMedio (y:=v) (by linarith only [h]))
        (show 0 ≤ (n:ℝ) by positivity)
      linarith only [hs,he]
  · by_cases h : v < 0
    · exact hk.2 h
    · have hs : 0 ≤ fibra x F k := by
        refine sum_nonneg (fun i _ => sum_nonneg (fun j _ => ?_))
        split
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have he : 1 ≤ Real.exp v := by linarith only [h,Real.add_one_le_exp v]
      exact le_trans (le_mul_of_one_le_right (by positivity) he)
        (le_add_of_nonneg_left hs)

theorem intDa (hx : Minimo x) :
    (∀ k, fibra x idD k + (n:ℝ)*Real.exp (x.d k) = n) ∧
    (∀ k, fibra x idA k + (n:ℝ)*Real.exp (x.a k) = n) := by
  constructor
  · intro k
    apply intOblicua intInyD (hx.d k)
    intro i j hij
    rw [z,hij]
    linarith only [(hx.caja.1 i).2,(hx.caja.2.1 j).2,(hx.caja.2.2.2 (idA i j)).2]
  · intro k
    apply intOblicua intInyA (hx.a k)
    intro i j hij
    rw [z,hij]
    linarith only [(hx.caja.1 i).2,(hx.caja.2.1 j).2,(hx.caja.2.2.1 (idD i j)).2]

end
end ReinasEquilibrio

