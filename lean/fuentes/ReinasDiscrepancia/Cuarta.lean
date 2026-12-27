import ReinasDiscrepancia.CuartaMeta

namespace ReinasDiscrepancia
open ReinasMascara Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem normaCuarta : LeyNormaCuarta := by
  intro m E r ht z
  let C := fun p : Fin m × Fin m => ∑ i, E i p.1 * E i p.2
  let Z := fun p : Fin m × Fin m => z p.1 * z p.2
  let s := ∑ j, (z j)^2
  -- Se agrupan los productos por el par de columnas.
  have fila (i : Fin m) : (∑ j, E i j * z j)^2 =
      ∑ p : Fin m × Fin m, E i p.1 * E i p.2 * Z p := by
    simp only [Z,sq,Fintype.sum_prod_type,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  have hE : (∑ i, (∑ j, E i j * z j)^2) = ∑ p, C p * Z p := by
    simp only [fila]
    rw [sum_comm]
    simp only [C,sum_mul]
  have par (p : Fin m × Fin m) : (C p)^2 =
      ∑ q : Fin m × Fin m, E q.1 p.1 * E q.2 p.1 * E q.2 p.2 * E q.1 p.2 := by
    simp only [C,sq,Fintype.sum_prod_type,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  have hC : (∑ p, (C p)^2) = cuatroTraza E := by
    simp only [par]
    rw [sum_comm]
    simp only [Fintype.sum_prod_type,cuatroTraza]
  have hZ : (∑ p, (Z p)^2) = s^2 := by
    rw [sq s]
    simp only [Z,s,Fintype.sum_prod_type,mul_pow,sum_mul,mul_sum]
    exact sum_comm
  have h := sum_mul_sq_le_sq_mul_sq univ C Z
  rw [←hE,hC,hZ] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg s))
  rw [show r^4 * s^2 = (r^2 * s)^2 by ring] at h'
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_not_gt fun hbad =>
    (not_lt_of_ge h') (pow_lt_pow_left₀ hbad (mul_nonneg (sq_nonneg r) hs) (by decide : 2 ≠ 0))

theorem segundaSuma : LeySegundaSuma := by
  intro m V E γ r hV hr hγ ht z hz
  let A := fun i => ∑ j, V i j * z j
  let B := fun i => ∑ j, E i j * z j
  let s := ∑ j, (z j)^2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hA : (∑ i, (A i)^2) ≤ (1-γ)^2 * s := hV z hz
  have hB : (∑ i, (B i)^2) ≤ r^2 * s := normaCuarta ht z
  have hAB : (∑ i, A i * B i) ≤ (1-γ) * r * s := by
    have h := (sum_mul_sq_le_sq_mul_sq univ A B).trans
      (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hs))
    rw [show (1-γ)^2 * s * (r^2 * s) = ((1-γ)*r*s)^2 by ring] at h
    have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hr) hs
    by_contra! hbad
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ hbad hpos (by decide : 2 ≠ 0))
  have suma (i : Fin m) : (∑ j, (V i j + E i j) * z j)^2 =
      (A i)^2 + (B i)^2 + 2 * (A i * B i) := by
    simp only [add_mul,sum_add_distrib,A,B]
    ring
  change (∑ i, (∑ j, (V i j + E i j) * z j)^2) ≤ (1-(γ-r))^2 * s
  simp only [suma,sum_add_distrib,←mul_sum]
  linarith only [hA,hB,hAB]

end
end ReinasDiscrepancia
