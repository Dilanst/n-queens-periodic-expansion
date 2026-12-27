import ReinasEquilibrio.Paso
import ReinasEquilibrio.SaltosMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Filter Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n m : ℕ}

/-- Un paquete de saltos consecutivos en una diagonal, sin repetición,
no supera la variación total de esa familia. -/
theorem ejeConsecutivo (v : Fin m → ℝ) (F G : Fin n → Fin m)
    (hf : Function.Injective F) (hg : ∀ i, (F i).val + 1 = (G i).val) :
    ∑ i, |v (G i) - v (F i)| ≤ vt v := by
  let j : Fin n → Fin (m-1) := fun i =>
    ⟨(F i).val,by have h := hg i; have h' := (G i).isLt; omega⟩
  have hj : Function.Injective j := by
    intro i k h
    have h₀ := congrArg Fin.val h
    exact hf (Fin.ext h₀)
  have h : (∑ i ∈ univ.image j, |salto v i|) ≤ vt v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  have ha (i : Fin n) : antes (j i) = F i := Fin.ext rfl
  have hd (i : Fin n) : despues (j i) = G i := Fin.ext (hg i)
  rw [sum_image hj.injOn] at h
  simpa only [salto,ha,hd] using h

theorem ejePareja (v : Fin m → ℝ) (F G : Fin n → Fin m)
    (hf : Function.Injective F) (hg : Function.Injective G)
    (h : (∀ i, (F i).val + 1 = (G i).val) ∨ (∀ i, (G i).val + 1 = (F i).val)) :
    ∑ i, |v (G i) - v (F i)| ≤ vt v := by
  rcases h with he|he
  · exact ejeConsecutivo v F G hf he
  · simp_rw [abs_sub_comm (v (G _))]
    exact ejeConsecutivo v G F hg he

theorem ejeInversaUno {x y : ℝ} (hy : y ≤ 4000) :
    y - x ≤ Real.exp 4000 * |Real.exp (-y) - Real.exp (-x)| := by
  have he : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hi := Real.add_one_le_exp (y-x)
  rw [sub_eq_add_neg,Real.exp_add] at hi
  have h1 := mul_le_mul_of_nonneg_left
    (neg_le_abs (Real.exp (-y) - Real.exp (-x))) (Real.exp_pos y).le
  refine le_trans (b:=Real.exp y * |Real.exp (-y) - Real.exp (-x)|) ?_
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (abs_nonneg _))
  linarith only [hi,he,h1]

theorem ejeInversa {x y : ℝ} (hx : x ≤ 4000) (hy : y ≤ 4000) :
    |y - x| ≤ Real.exp 4000 * |Real.exp (-y) - Real.exp (-x)| := by
  refine abs_le.mpr ⟨?_,ejeInversaUno hy⟩
  have h := ejeInversaUno (x:=y) hx
  rw [abs_sub_comm] at h
  linarith only [h]

/-- El eje se suprime con su propia ecuación, conservando la misma
columna transversal al comparar las dos sumas. -/
theorem ejeGeneral {r c : Fin n → ℝ} {d a : Fin (2*n) → ℝ}
    {D A : Fin n → Fin n → Fin (2*n)}
    (hn : 0 < n)
    (hr : ∀ i, r i ≤ 4000) (hc : ∀ j, c j ≤ 4000)
    (hd : ∀ k, d k ≤ 0) (ha : ∀ k, a k ≤ 0)
    (hD : ∀ i, Function.Injective (D i)) (hA : ∀ i, Function.Injective (A i))
    (hD' : ∀ i i' : Fin n, i.val + 1 = i'.val →
      (∀ j, (D i j).val + 1 = (D i' j).val) ∨ (∀ j, (D i' j).val + 1 = (D i j).val))
    (hA' : ∀ i i' : Fin n, i.val + 1 = i'.val →
      ∀ j, (A i j).val + 1 = (A i' j).val)
    (he : ∀ i, (∑ j, Real.exp (r i + c j + d (D i j) + a (A i j))) = n)
    (hv : vt d + vt a ≤ reserva) :
    Saltos r ((Real.exp 4000 * (Real.exp 4000 * reserva))/n) := by
  intro i k h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let f := fun i j => c j + d (D i j) + a (A i j)
  have hh (u : Fin n) :
      (∑ j, Real.exp (f u j)) = (n:ℝ) * Real.exp (-r u) := by
    calc
      _ = ∑ j, Real.exp (r u + c j + d (D u j) + a (A u j)) * Real.exp (-r u) := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [← Real.exp_add]
        unfold f
        congr 1
        ring
      _ = _ := by rw [← sum_mul,he]
  have hf (u j) : f u j ≤ 4000 := by
    unfold f
    linarith only [hc j, hd (D u j), ha (A u j)]
  have ht (j) : |Real.exp (f k j) - Real.exp (f i j)| ≤
      Real.exp 4000 * (|d (D k j) - d (D i j)| + |a (A k j) - a (A i j)|) := by
    refine (pasoExp (hf i j) (hf k j)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [show f k j - f i j = (d (D k j) - d (D i j)) + (a (A k j) - a (A i j))
      by unfold f; ring]
    exact abs_add_le _ _
  have hu : |(∑ j, Real.exp (f k j)) - ∑ j, Real.exp (f i j)| ≤
      Real.exp 4000 * reserva := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => ht j)).trans ?_)
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (ejePareja d (D i) (D k) (hD i) (hD k) (hD' i k h))
        (ejeConsecutivo a (A i) (A k) (hA i) (hA' i k h))).trans hv) (Real.exp_pos _).le
  rw [hh,hh,← mul_sub,abs_mul,abs_of_pos hn'] at hu
  refine (ejeInversa (hr i) (hr k)).trans ?_
  rw [le_div_iff₀ hn',mul_assoc,mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

theorem ejes : LeyEjes := by
  refine ⟨Real.exp 4000 * (Real.exp 4000 * reserva), by unfold reserva alto bajo; positivity, ?_⟩
  intro n hn x he hv
  obtain ⟨r,c,d,a⟩ := he.caja
  constructor
  · refine ejeGeneral (D:=idD) (A:=idA) (by omega) (fun i => (r i).2) (fun j => (c j).2)
      (fun k => (d k).2) (fun k => (a k).2) ?_ ?_ ?_ ?_ he.r hv
    · intro i j k h
      apply Fin.ext
      have ht := congrArg Fin.val h
      simp only [idD] at ht
      omega
    · intro i j k h
      apply Fin.ext
      have ht := congrArg Fin.val h
      simp only [idA] at ht
      omega
    · intro i k h
      left
      intro j
      simp only [idD]
      omega
    · intro i k h j
      simp only [idA]
      omega
  · refine ejeGeneral (D:=fun i j => idD j i) (A:=fun i j => idA j i) (by omega)
      (fun i => (c i).2) (fun j => (r j).2) (fun k => (d k).2) (fun k => (a k).2) ?_ ?_ ?_ ?_ ?_ hv
    · intro i j k h
      apply Fin.ext
      have ht := congrArg Fin.val h
      simp only [idD] at ht
      omega
    · intro i j k h
      apply Fin.ext
      have ht := congrArg Fin.val h
      simp only [idA] at ht
      omega
    · intro i k h
      right
      intro j
      simp only [idD]
      omega
    · intro i k h j
      simp only [idA]
      omega
    · intro i
      simpa only [p,z,add_comm (x.c i)] using he.c i

end
end ReinasEquilibrio
