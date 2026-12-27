import ReinasGanancia.EnunciadosInversa

namespace ReinasGanancia
open Finset

theorem regulariza : LeyRegulariza := by
  intro R _ K L hd hi m
  have com : Commute L K := by
    rw [add_mul, one_mul] at hd
    rw [mul_add, mul_one] at hi
    exact add_left_cancel (hi.trans hd.symm)
  have par : (-K)^(2*m) = K^m * K^m := by
    rw [pow_mul, neg_sq, ← pow_mul, two_mul, pow_add]
  have suma : (∑ i ∈ range (2*m), (-K)^i) = L - L * (-K)^(2*m) := by
    calc
      _ = L * ((1 - -K) * ∑ i ∈ range (2*m), (-K)^i) := by
        rw [← mul_assoc, sub_neg_eq_add, hi, one_mul]
      _ = _ := by rw [mul_neg_geom_sum, mul_sub, mul_one]
  rw [suma, par, ← mul_assoc, (com.pow_right m).eq, sub_add_cancel]

/-- Las identidades se evalúan para el par elegido, sin pasar de una
igualdad casi por doquier a una afirmación sobre la diagonal. -/
theorem caras : LeyCaras := by
  intro ι E _ _ N R h
  obtain ⟨resta, col, eval⟩ := h
  have inv (v : E) : N.L v + N.K (N.L v) = v := by
    have e := LinearMap.congr_fun N.der v
    simpa only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply] using e
  have aut (u v : E) : N.q u (N.L v) = N.q (N.L u) v := by
    calc
      _ = N.q (N.L u + N.K (N.L u)) (N.L v) := by rw [inv]
      _ = N.q (N.L u) (N.L v + N.K (N.L v)) := by
        rw [map_add, LinearMap.add_apply, N.adj, map_add]
      _ = _ := by rw [inv]
  have sim (x y : ι) : N.J x y = N.J y x := by
    unfold Nucleo.J
    rw [N.simH x y, aut, N.simq (N.L (N.c x))]
  have rep (y : ι) : R (fun x => N.J x y) (-(N.L (N.c y))) := by
    have r := resta _ _ _ _ (eval (N.L (N.c y))) (col y)
    have e : N.K (N.L (N.c y)) - N.c y = -(N.L (N.c y)) := by
      apply sub_eq_iff_eq_add.mpr
      conv_rhs => rhs; rw [← inv (N.c y)]
      rw [neg_add_cancel_left]
    rw [e] at r
    simpa only [Nucleo.J, sub_eq_add_neg, add_comm] using r
  have izq (x y : ι) : N.J x y + N.H x y + N.q (N.c x) (-(N.L (N.c y))) = 0 := by
    unfold Nucleo.J
    rw [map_neg]
    ring
  refine ⟨?_, rep, ?_, ?_⟩
  · intro y k
    cases k with
    | zero => simpa only [Nucleo.iterada, pow_zero, Module.End.one_apply] using col y
    | succ k =>
      rw [pow_succ', Module.End.mul_apply]
      exact eval ((N.K^k) (N.c y))
  · intro x
    rw [show N.J x = (fun y => N.J y x) from funext (sim x)]
    exact rep x
  · intro x y
    refine ⟨sim x y, izq x y, ?_⟩
    rw [sim x y, N.simH x y]
    exact izq y x

theorem expansionJ : LeyExpansionJ := by
  intro ι E _ _ N m x y
  have pot (k : ℕ) (u v : E) : N.q u ((N.K^k) v) = N.q ((N.K^k) u) v := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' N.K k, Module.End.mul_apply, ← N.adj, ih, ← Module.End.mul_apply,
        ← pow_succ, pow_succ' N.K k, Module.End.mul_apply]
  have signo (k : ℕ) (u v : E) :
      N.q u (((-N.K)^k) v) = (-1:ℝ)^k * N.q u ((N.K^k) v) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (-N.K), Module.End.mul_apply, LinearMap.neg_apply, map_neg,
        ← N.adj, ih, pow_succ (-1:ℝ), pow_succ' N.K, Module.End.mul_apply, ← N.adj]
      ring
  have suma (r : ℕ) : N.q (N.c x) ((∑ i ∈ range r, (-N.K)^i) (N.c y)) =
      ∑ k ∈ range r, (-1:ℝ)^(k+1+1) * N.iterada (k+1) x y := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, sum_range_succ, LinearMap.add_apply, map_add, ih, signo,
        Nucleo.iterada, pow_succ (-1:ℝ) (r+1), pow_succ (-1:ℝ) r]
      ring
  unfold Nucleo.J
  conv_lhs => rhs; rhs; lhs; rw [regulariza N.der N.izq m]
  rw [LinearMap.add_apply, map_add, suma, Module.End.mul_apply, Module.End.mul_apply,
    pot m, sum_range_succ']
  simp only [Nucleo.iterada, zero_add, pow_one, neg_one_mul]
  ring

end ReinasGanancia
