import ReinasExistencia.EnunciadosInversa

namespace ReinasExistencia

theorem productoFila : LeyProductoFila := by
  intro ι _ A B c d hA hB i j
  have hd := (abs_nonneg _).trans (hB i j)
  rw [Matrix.mul_apply]
  calc
    |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A i k| * d := by
      refine Finset.sum_le_sum ?_
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB k j) (abs_nonneg _)
    _ = (∑ k, |A i k|) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ c * d := mul_le_mul_of_nonneg_right (hA i) hd

theorem productoColumna : LeyProductoColumna := by
  intro ι _ A B c d hA hB i j
  have hc := (abs_nonneg _).trans (hA i j)
  rw [Matrix.mul_apply]
  calc
    |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, c * |B k j| := by
      refine Finset.sum_le_sum ?_
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA i k) (abs_nonneg _)
    _ = c * ∑ k, |B k j| := (Finset.mul_sum _ _ _).symm
    _ ≤ c * d := mul_le_mul_of_nonneg_left (hB j) hc

/-- Un factor da la cota por entrada. Cada nueva multiplicación a la
izquierda aporta el factor b h por la suma absoluta de la fila. -/
theorem potenciaMatriz : LeyPotenciaMatriz := by
  intro ι _ _ T a b h hT hfil p
  induction p with
  | zero => simpa using hT
  | succ p ih =>
    intro i j
    rw [pow_succ' T (p+1)]
    calc
      |(T * T^(p+1)) i j| ≤ b * h * (a * b^p * h^(p+2)) := productoFila hfil ih i j
      _ = a * b^(p+1) * h^(p+1+2) := by ring

/-- La identidad geométrica se aplica por la izquierda y sólo se usa XW = I. -/
theorem identidadInversa : LeyIdentidadInversa := by
  intro ι _ _ X W V D p hX
  have hVD : V * D = 1 - defectoMatriz V D := by
    rw [defectoMatriz, sub_sub_cancel]
  have hVL : V * aproximanteMatriz V D p = 1 - (defectoMatriz V D)^(p+1) := by
    rw [aproximanteMatriz, ← mul_assoc, hVD, mul_neg_geom_sum]
  have hpot : (defectoMatriz V D)^(p+1) = 1 - V * aproximanteMatriz V D p := by
    rw [hVL, sub_sub_cancel]
  rw [hpot, sub_mul, ← add_sub_assoc, sub_add_cancel, mul_sub, mul_one, ← mul_assoc, hX, one_mul]

theorem inversa : LeyInversa := by
  intro ι _ _ X W V D p a b C e F h datos i j
  obtain ⟨hX, hT, hfil, hC, hWV, hcol⟩ := datos
  have hVW (r s : ι) : |(V - W) r s| ≤ e * h^(p+2) := by
    rw [← neg_sub W V, Matrix.neg_apply, abs_neg]
    exact hWV r s
  have hres (r s : ι) :
      |((defectoMatriz V D)^(p+1) + (V - W) * aproximanteMatriz V D p) r s| ≤
        (a * b^p + e * F) * h^(p+2) := by
    rw [Matrix.add_apply]
    calc
      _ ≤ |((defectoMatriz V D)^(p+1)) r s| + |((V - W) * aproximanteMatriz V D p) r s| :=
        abs_add_le _ _
      _ ≤ a * b^p * h^(p+2) + e * h^(p+2) * F :=
        add_le_add (potenciaMatriz hT hfil p r s) (productoColumna hVW hcol r s)
      _ = (a * b^p + e * F) * h^(p+2) := by ring
  rw [identidadInversa V D p hX, mul_assoc C]
  exact productoFila hC hres i j

theorem inversaEscalada : LeyInversaEscalada := by
  intro ι _ _ X W V D p a b C e F h datos hh i j
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, mul_assoc _ (h^(p+1)) h, ← pow_succ]
  exact inversa datos i j

end ReinasExistencia
