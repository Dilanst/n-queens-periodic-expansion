import ReinasOperador.EnunciadosRestos
import ReinasOperador.Factorial
import Mathlib.Algebra.BigOperators.Field

namespace ReinasOperador
open Finset

theorem adjuntaIns : LeyAdjuntaIns := by
  intro N h B F c hp hh
  obtain ⟨cero,borde,paso,_⟩ := coeficienteIns
  let d : ℕ → ℕ → ℝ := fun h k => ∑ i ∈ range (k+1), coefIns h i * c (k-i)
  have e (j : ℕ) : geometrica j (d j) = d (j+1) := by
    funext k
    induction k with
    | zero =>
      change d j 0 = d (j+1) 0
      simp [d, cero]
    | succ k ih =>
      change d j (k+1) + (j:ℝ)*geometrica j (d j) k = d (j+1) (k+1)
      rw [ih]
      unfold d
      conv_lhs => lhs; rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ']
      simp only [paso, cero, Nat.succ_sub_succ_eq_sub, add_mul, mul_assoc, sum_add_distrib, mul_sum]
      ring
  change Paquete N (2^h*B) (fun u => F u * insercion h u) (d h)
  induction h with
  | zero =>
    have d0 : d 0 = c := by
      funext k
      unfold d
      rw [sum_range_succ']
      simp [borde,cero]
    simpa only [d0, pow_zero, one_mul, insercion, range_zero, prod_empty, mul_one] using hp
  | succ h ih =>
    have h' := Paquete.polo h (by omega) (ih (by omega))
    rw [e, ← mul_assoc, ← pow_succ'] at h'
    simpa only [insercion, prod_range_succ, mul_assoc] using h'

/-- Estimación directa en la semirrecta positiva por recurrencia de
los restos. El grado k no figura en la hipótesis de radio. -/
theorem colaPaquete : LeyColaPaquete := by
  intro N B x F c hp hx hn
  let r := 2*(N:ℝ)*x
  have hr : 0 ≤ r := by unfold r; positivity
  induction hp with
  | constante z =>
    refine ⟨abs_nonneg _, ?_⟩
    intro k
    cases k with
    | zero => simp [residuo]
    | succ k =>
      simp only [residuo, sum_range_succ', Nat.succ_ne_zero, if_false, zero_mul,
        sum_const_zero, zero_add, if_true, pow_zero, mul_one, sub_self, abs_zero]
      positivity
  | mayor h le ih =>
    exact ⟨ih.1.trans le, fun k => (ih.2 k).trans (mul_le_mul_of_nonneg_right le (pow_nonneg hr k))⟩
  | suma h h' ih ih' =>
    refine ⟨add_nonneg ih.1 ih'.1, ?_⟩
    intro k
    unfold residuo
    simp only [add_mul, sum_add_distrib]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ih.2 k) (ih'.2 k))
  | @polo B F c i hi h ih =>
    have hb := ih.1
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
    have hx' : (i:ℝ)*x ≤ 1/2 := (mul_le_mul_of_nonneg_right hi' hx).trans hn
    have den : 0 < 1 - (i:ℝ)*x := by linarith only [hx']
    let G := fun u : ℝ => F u * (1 - (i:ℝ)*u)⁻¹
    let d := geometrica i c
    have gf : G x = F x + (i:ℝ)*x * G x := by
      have e : G x * (1 - (i:ℝ)*x) = F x := by
        unfold G
        rw [mul_assoc, inv_mul_cancel₀ den.ne', mul_one]
      linarith only [e]
    have paso (k : ℕ) : residuo G d (k+1) x =
        residuo F c (k+1) x + (i:ℝ)*x*residuo G d k x := by
      have coef (j : ℕ) : d (j+1) = c (j+1) + (i:ℝ)*d j := rfl
      have e : (∑ j ∈ range (k+1), d j*x^j) =
          (∑ j ∈ range (k+1), c j*x^j) + (i:ℝ)*x*(∑ j ∈ range k, d j*x^j) := by
        conv_lhs => rw [sum_range_succ']
        conv_rhs => lhs; rw [sum_range_succ']
        simp only [coef, show d 0 = c 0 by rfl, add_mul, sum_add_distrib, mul_sum]
        rw [add_right_comm _ (c 0*x^0)]
        congr 2
        exact sum_congr rfl (fun _ _ => by ring)
      unfold residuo
      rw [e]
      linarith only [gf]
    refine ⟨by positivity, ?_⟩
    intro k
    change |residuo G d k x| ≤ 2*B*r^k
    induction k with
    | zero =>
      have hF : |F x| ≤ B := by simpa [residuo] using ih.2 0
      simp only [residuo, range_zero, sum_empty, sub_zero, pow_zero, mul_one, G]
      rw [← div_eq_mul_inv, abs_div, abs_of_pos den, div_le_iff₀ den]
      linarith only [hF, mul_le_mul_of_nonneg_left hx' hb]
    | succ k ik =>
      rw [paso]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*x)]
      have h2 : (i:ℝ)*x ≤ r/2 := by
        unfold r
        linarith only [mul_le_mul_of_nonneg_right hi' hx]
      apply (add_le_add (ih.2 (k+1)) (mul_le_mul h2 ik (abs_nonneg _)
        (by positivity : 0 ≤ r/2))).trans
      unfold r
      exact le_of_eq (by ring)

/-- El rectángulo de grados usa el mismo 2N+5J+2 que la prueba
por costes. Se conserva la precisión entera J+1 que exige la suma. -/
theorem rectangulo : LeyRectangulo := by
  intro N s F c hs hsN hp J
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hs1 : 2*(N:ℝ) ≤ s := by linarith only [hs, hsN, sq_nonneg (2*(N:ℝ)-1)]
  have hn : (N:ℝ)*(1/s) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hs0]
    linarith only [hs1]
  let z := 2*(N:ℝ)*(1/s)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz1 : z ≤ 1 := by unfold z; linarith only [hn]
  have hz2 : z^2*s ≤ 1 := by
    unfold z
    rw [← mul_div_assoc, mul_one, div_pow, sq s, ← div_div, div_mul_cancel₀ _ hs0.ne']
    exact (div_le_one hs0).mpr hsN
  have cada (a : ℕ) (ha : a < N) :
      |residuo (F a) (c a) (gradoAux N J+1) (1/s)| ≤ (1/2:ℝ)^(a+1) / s^(J+1) := by
    apply ((colaPaquete (hp a ha) (by positivity) hn).2 _).trans
    rw [le_div_iff₀ (pow_pos hs0 _)]
    have hgrado : 2*(a+1+(J+1)) ≤ gradoAux N J + 1 := by unfold gradoAux; omega
    calc
      _ ≤ (s/2)^(a+1) * z^(2*(a+1+(J+1))) * s^(J+1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz1 hgrado) (by positivity))
          (by positivity)
      _ = (1/2:ℝ)^(a+1) * (z^2*s)^(a+1+(J+1)) := by
        rw [pow_mul, mul_pow (z^2) s, pow_add s, show s/2 = s*(1/2) by ring, mul_pow s (1/2)]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hz2)
  have geom (n : ℕ) : (∑ a ∈ range n, (1/2:ℝ)^(a+1)) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ _ (_+1), ← sum_mul, pow_one]
      linarith only [ih]
  apply (sum_le_sum (fun a h => cada a (mem_range.mp h))).trans
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (geom _) (by positivity)

theorem exceso : LeyExceso := by
  intro N J A s ha hs hr
  have ratio (j : ℕ) (hj : j+1 ≤ costeMax N J) :
      2*mayorante A s (j+1) ≤ mayorante A s j := by
    have hcast : ((j+1:ℕ):ℝ) ≤ costeMax N J := by exact_mod_cast hj
    have cost : 2*A*((j+1:ℕ):ℝ)^51 ≤ s :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcast 51)
        (by positivity : (0:ℝ) ≤ 2*A)).trans hr
    have hpos : 0 ≤ mayorante A s j := by unfold mayorante; positivity
    calc
      _ = mayorante A s j * (2*A*((j+1:ℕ):ℝ)^51/s) := by
        unfold mayorante
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ A, pow_succ s]
        ring
      _ ≤ _ := mul_le_of_le_one_right hpos ((div_le_one hs).mpr cost)
  have cola (n j : ℕ) (h : j+n ≤ costeMax N J+1) :
      (∑ i ∈ range n, mayorante A s (j+i)) ≤ 2*mayorante A s j := by
    induction n generalizing j with
    | zero => simp; unfold mayorante; positivity
    | succ n ih =>
      rw [sum_range_succ', Nat.add_zero]
      by_cases hn : n = 0
      · rw [hn, range_zero, sum_empty, zero_add]
        have h0 : 0 ≤ mayorante A s j := by unfold mayorante; positivity
        linarith only [h0]
      have r := ratio j (by omega)
      have sh : (∑ i ∈ range n, mayorante A s (j+(i+1))) =
          ∑ i ∈ range n, mayorante A s (j+1+i) :=
        sum_congr rfl (fun i _ => by rw [show j+(i+1) = j+1+i by omega])
      rw [sh]
      linarith only [r, ih (j+1) (by omega)]
  exact cola _ _ (by unfold costeMax; omega)

end ReinasOperador
