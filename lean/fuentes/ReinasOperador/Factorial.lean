import ReinasOperador.EnunciadosFactorial

namespace ReinasOperador
open Finset

theorem valorFondo : LeyFondo := by
  intro M h
  simp [fondo, Fintype.card_perm, mul_div_assoc, mul_comm]

/-- La recurrencia añade una pareja de índices y conserva exactamente
el factor de normalización. Incluye el caso sin índices libres. -/
theorem factorial : LeyFactorial := by
  intro M h hM
  induction h with
  | zero =>
    have hp : 0 < fondo M 0 := by
      rw [valorFondo, Nat.sub_zero]
      have hf : (0:ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
      cases M with
      | zero => simp
      | succ M => positivity
    rw [div_self hp.ne']
    simp [insercion]
  | succ h ih =>
    have hm : (h:ℝ) < M := by exact_mod_cast (show h < M by omega)
    have hp : 0 < (M:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg h) hm
    have e : 1 - (h:ℝ)*(1/M) = ((M:ℝ)-h)/M := by
      rw [sub_div, div_self hp.ne', ← mul_div_assoc, mul_one]
    have hd : 1 - (h:ℝ)*(1/M) ≠ 0 := e ▸ (div_pos (sub_pos.mpr hm) hp).ne'
    have paso : fondo M (h+1) * (1 - (h:ℝ)*(1/M)) = fondo M h := by
      have eq : M-h = M-(h+1)+1 := by omega
      have hc : ((M-(h+1)+1:ℕ):ℝ) = (M:ℝ)-h := by
        rw [← eq, Nat.cast_sub (by omega)]
      rw [valorFondo, valorFondo, e, eq, Nat.factorial_succ, Nat.cast_mul, hc, pow_succ]
      ring
    have crece : insercion (h+1) (1/M) = insercion h (1/M) * (1 - (h:ℝ)*(1/M))⁻¹ :=
      prod_range_succ _ _
    rw [crece, ← ih (by omega), ← div_eq_mul_inv, eq_div_iff hd, div_mul_eq_mul_div, paso]

theorem coeficienteIns : LeyCoefIns := by
  have cero (h : ℕ) : coefIns h 0 = 1 := by cases h <;> rfl
  have borde (k : ℕ) : coefIns 0 (k+1) = 0 := rfl
  have paso (h k : ℕ) :
      coefIns (h+1) (k+1) = coefIns h (k+1) + (h:ℝ)*coefIns (h+1) k := rfl
  refine ⟨cero, borde, paso, ?_⟩
  intro h
  induction h with
  | zero =>
    intro k
    cases k with
    | zero => rw [cero]; exact zero_le_one
    | succ k => rw [borde]
  | succ h ih =>
    intro k
    induction k with
    | zero => rw [cero]; exact zero_le_one
    | succ k ik =>
      rw [paso]
      exact add_nonneg (ih _) (mul_nonneg (Nat.cast_nonneg _) ik)

/-- La recurrencia de la marca determina la serie multiplicada por T₀.
No hace falta suponer que T₀ es invertible ni evaluar una serie infinita. -/
theorem marcaFormal : LeyMarca := by
  intro T recT h
  obtain ⟨cero, borde, paso, _⟩ := coeficienteIns
  induction h with
  | zero =>
    intro k
    rw [sum_range_succ']
    simp only [borde, zero_mul, sum_const_zero, zero_add, cero, one_mul, Nat.sub_zero]
    cases k <;> simp [marca]
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      have eq : marca T (h+1) 0 = marca T h 0 := recT _ _
      rw [eq, ih]
      simp [cero]
    | succ k ik =>
      have eq : marca T (h+1) (k+1) = marca T h (k+1) + (h:ℝ)*marca T (h+1) k := by
        rw [recT h (k+1), recT h k, marca, sub_add_cancel]
      rw [eq, ih, ik]
      conv_lhs => lhs; rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ']
      simp only [paso, cero, Nat.succ_sub_succ_eq_sub, add_mul, mul_assoc, sum_add_distrib, mul_sum]
      ring

theorem pasoResto : LeyPasoResto := by
  intro h k u hu
  obtain ⟨cero, _, paso, _⟩ := coeficienteIns
  have e : insercion (h+1) u = insercion h u + ((h:ℝ)*u)*insercion (h+1) u := by
    have he : insercion (h+1) u * (1 - (h:ℝ)*u) = insercion h u := by
      unfold insercion
      rw [prod_range_succ, mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hu).ne', mul_one]
    linarith only [he]
  have corte : corteIns (h+1) (k+1) u = corteIns h (k+1) u + ((h:ℝ)*u)*corteIns (h+1) k u := by
    unfold corteIns
    conv_lhs => rw [sum_range_succ']
    conv_rhs => lhs; rw [sum_range_succ']
    simp only [paso, cero, add_mul, sum_add_distrib, mul_sum]
    rw [add_right_comm _ (1*u^0)]
    congr 2
    exact sum_congr rfl (fun _ _ => by ring)
  unfold restoIns
  rw [corte]
  linarith only [e]

theorem restoUniforme : LeyRestoIns := by
  intro k h u hu
  have pos (n : ℕ) : 0 ≤ pesoIns n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have crece (n : ℕ) : pesoIns (n+1) = pesoIns n + (n:ℝ) := sum_range_succ _ _
  have en (n : ℕ) (hn : pesoIns n*u < 1) : 0 ≤ insercion n u := by
    refine prod_nonneg ?_
    intro i hi
    have hi' : (i:ℝ) ≤ pesoIns n :=
      single_le_sum (f := fun j : ℕ => (j:ℝ)) (fun _ _ => Nat.cast_nonneg _) hi
    exact inv_nonneg.mpr (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hi' hu).trans hn.le))
  induction k generalizing h with
  | zero =>
    intro hh
    simpa [restoIns, corteIns] using en h hh
  | succ k ik =>
    induction h with
    | zero =>
      intro _
      simp [restoIns, insercion, corteIns, coefIns, pesoIns, sum_range_succ']
    | succ h ih =>
      intro hh
      have hw := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg h : (0:ℝ) ≤ h)
        (a := pesoIns h)) hu
      rw [← crece] at hw
      have hprev := hw.trans_lt hh
      have hdelta : (h:ℝ)*u < 1 := by
        rw [crece, add_mul] at hh
        linarith only [hh, mul_nonneg (pos h) hu]
      have hinc : insercion h u ≤ insercion (h+1) u := by
        have b := en (h+1) hh
        have he : insercion (h+1) u * (1 - (h:ℝ)*u) = insercion h u := by
          unfold insercion
          rw [prod_range_succ, mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hdelta).ne', mul_one]
        rw [← he]
        exact mul_le_of_le_one_right b (sub_le_self _ (by positivity))
      obtain ⟨ha, ha'⟩ := ih hprev
      obtain ⟨hb, hb'⟩ := ik (h+1) hh
      have hd : 0 ≤ (h:ℝ)*u := by positivity
      have hp := mul_nonneg (pos h) hu
      have ht : insercion h u * (pesoIns h*u)^k ≤ insercion (h+1) u * (pesoIns (h+1)*u)^k :=
        mul_le_mul hinc (pow_le_pow_left₀ hp hw k) (pow_nonneg hp k) (en (h+1) hh)
      rw [pasoResto h k u hdelta]
      refine ⟨add_nonneg ha (mul_nonneg hd hb), ?_⟩
      rw [pow_succ, ← mul_assoc] at ha'
      apply (add_le_add (ha'.trans (mul_le_mul_of_nonneg_right ht hp))
        (mul_le_mul_of_nonneg_left hb' hd)).trans
      rw [crece]
      exact le_of_eq (by ring)

theorem factorialUniforme : LeyFactorialUniforme := by
  intro h M hm hh hc J
  let u := 1/(M:ℝ)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hu : 0 ≤ u := by unfold u; positivity
  have hp : 0 ≤ pesoIns h := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have ht : pesoIns h*u ≤ 1/2 := by
    unfold u
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hm' (by norm_num : (0:ℝ) < 2)]
    linarith only [hc]
  have he := ht.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have b0 := (restoUniforme 1 h hu he).2
  have eq : corteIns h 1 u = 1 := by simp [corteIns, coeficienteIns.1]
  rw [restoIns, eq, pow_one] at b0
  have hb : 0 ≤ insercion h u := by
    simpa [restoIns, corteIns] using (restoUniforme 0 h hu he).1
  have b2 : insercion h u ≤ 2 := by
    linarith only [b0, mul_le_mul_of_nonneg_left ht hb]
  rw [factorial hh]
  change |restoIns h (J+1) u| ≤ _
  obtain ⟨lo, hi⟩ := restoUniforme (J+1) h hu he
  rw [abs_of_nonneg lo]
  exact hi.trans (mul_le_mul_of_nonneg_right b2 (pow_nonneg (mul_nonneg hp hu) _))

end ReinasOperador
