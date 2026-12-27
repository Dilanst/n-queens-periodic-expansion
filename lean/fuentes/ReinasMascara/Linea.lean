import ReinasMascara.LineaMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
  {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ}

theorem lecturaCuatro : LeyLectura := by
  intro r s a i v t ht hi hv
  calc
    _ ≤ ∑ j ∈ a i, |v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ a i, t := sum_le_sum hv
    _ = ((a i).card:ℝ) * t := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht

theorem expDif {u w : ℝ} (hu : u ≤ 1) (hw : w ≤ 1) :
    |Real.exp u - Real.exp w| ≤ Real.exp 1 * |u-w| := by
  have aux (u w : ℝ) (h : u ≤ 1) : Real.exp u - Real.exp w ≤ Real.exp 1 * |u-w| := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w-u)) (Real.exp_pos u).le
    rw [←Real.exp_add,show u+(w-u)=w by ring] at he
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (abs_nonneg (u-w)))
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (u-w)) (Real.exp_pos u).le)
    linarith
  have h := aux w u hw
  rw [abs_sub_comm w] at h
  exact abs_le.mpr ⟨by linarith,aux u w hu⟩

theorem desdeExp {u : ℝ} (hu : |u| ≤ 1) :
    |u| ≤ Real.exp 1 * |Real.exp u - 1| := by
  rcases le_total 0 u with hp|hn
  · rw [abs_of_nonneg hp]
    have hh := Real.add_one_le_exp u
    exact le_trans (by linarith [le_abs_self (Real.exp u - 1)] : u ≤ |Real.exp u - 1|)
      (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr zero_le_one))
  · rw [abs_of_nonpos hn]
    have hl := (abs_le.mp hu).1
    have he := mul_le_mul_of_nonneg_right (show Real.exp (-u) ≤ Real.exp 1 from
      Real.exp_le_exp.mpr (by linarith)) (abs_nonneg (Real.exp u - 1))
    apply le_trans _ he
    apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs (Real.exp u - 1)) (Real.exp_pos (-u)).le)
    rw [mul_neg,mul_sub,←Real.exp_add,neg_add_cancel,Real.exp_zero]
    linarith [Real.add_one_le_exp (-u)]

theorem laterales (hd : 0 ≤ δ) (h : Banda a I J x g δ γ) {j : Fin r} (hj : j ∈ J) (v : Fin r → ℝ) :
    (∑ i ∈ I.filter (fun i => j ∈ a i), x i * |lectura a v i - v j|) ≤ δ * ∑ k, |v k| := by
  let S := I.filter (fun i => j ∈ a i)
  calc
    _ ≤ ∑ i ∈ S, ∑ k ∈ J.erase j, if k ∈ a i then x i * |v k| else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hji⟩ := mem_filter.mp hi
      have hh : (J.erase j).filter (fun k => k ∈ a i) = (a i).erase j := by
        ext k
        simp only [mem_filter,mem_erase]
        exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,h.vive i hi e.2⟩,e.2⟩⟩
      rw [←sum_filter,hh,←mul_sum,lectura,←add_sum_erase _ _ hji,add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (h.pos i hi)
    _ ≤ ∑ k ∈ J.erase j, δ * |v k| := by
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      obtain ⟨hkj,hk⟩ := mem_erase.mp hk
      have hh : S.filter (fun i => k ∈ a i) =
          I.filter (fun i => j ∈ a i ∧ k ∈ a i) := by ext; simp [S,and_assoc]
      rw [←sum_filter,hh,←sum_mul]
      exact mul_le_mul_of_nonneg_right (h.dos _ hj _ hk (Ne.symm hkj)) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg hd (abs_nonneg _))

theorem escala : LeyEscala := by
  intro r s a I J x v g δ γ hd h hv he j hj
  have hvj : |v j| ≤ 1 := by linarith [hv j]
  have h1 : |Real.exp (v j) * margen a I x j - 1| ≤ Real.exp 1 * (δ * ∑ k, |v k|) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (laterales hd h hj v) (Real.exp_pos 1).le)
    conv_lhs => rw [←he j hj,margen,margen,mul_sum,←sum_sub_distrib]
    rw [mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i hi
    have hi' := (mem_filter.mp hi).1
    have h0 := h.pos i hi'
    have h2 := lecturaCuatro (by norm_num : (0:ℝ) ≤ 1/4) (h.corta i hi') (fun k _ => hv k)
    have hl := expDif ((le_abs_self _).trans hvj)
      (show lectura a v i ≤ 1 by linarith only [h2,le_abs_self (lectura a v i)])
    rw [cambia,mul_comm (Real.exp (v j)),←mul_sub,abs_mul,abs_of_nonneg h0,
        abs_sub_comm (lectura a v i),mul_left_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left hl h0
  have h2 : |Real.exp (v j) - Real.exp (v j) * margen a I x j| ≤ Real.exp 1 * δ := by
    rw [show Real.exp (v j) - Real.exp (v j) * margen a I x j = Real.exp (v j) * (1-margen a I x j) by ring,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hm := h.falta _ hj
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hvj))
      (abs_le.mpr ⟨by linarith [hm.2],by linarith [hm.1]⟩) (abs_nonneg _) (Real.exp_pos _).le
  apply (desdeExp hvj).trans
  have hh := (abs_sub_le (Real.exp (v j)) (Real.exp (v j) * margen a I x j) 1).trans (add_le_add h2 h1)
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by ring)

end
end ReinasMascara
