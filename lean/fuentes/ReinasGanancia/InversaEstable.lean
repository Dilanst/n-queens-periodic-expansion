import ReinasGanancia.EnunciadosInversaEstable
import ReinasGanancia.InversaMalla

namespace ReinasGanancia
open ReinasExistencia Finset
open scoped Matrix

theorem contraccionFila : LeyContraccionFila := by
  intro ι _ T r ht x
  calc
    _ ≤ ∑ j, ∑ i, |x i * T i j| := by
      refine sum_le_sum ?_
      intro j _
      exact abs_sum_le_sum_abs (fun i => x i * T i j) univ
    _ = ∑ i, |x i| * (∑ j, |T i j|) := by
      rw [sum_comm]
      simp only [abs_mul, mul_sum]
    _ ≤ ∑ i, |x i| * r :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _))
    _ = _ := (sum_mul _ _ _).symm

/-- Un vector fila que anula W quedaría fijo por el defecto. La
contracción da inyectividad, y la dimensión finita da invertibilidad. -/
theorem inversionFinita : LeyInversionFinita := by
  intro ι _ _ W D d hd ht
  have unit : IsUnit W := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    intro x y eq
    change x ᵥ* W = y ᵥ* W at eq
    have fijo : (x-y) ᵥ* defectoMatriz W D = x-y := by
      rw [defectoMatriz, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul,
        Matrix.sub_vecMul, eq, sub_self, Matrix.zero_vecMul, sub_zero]
    have h := contraccionFila ht (x-y)
    rw [fijo] at h
    funext i
    have hi : |(x-y) i| ≤ ∑ j, |(x-y) j| :=
      single_le_sum (f := fun j => |(x-y) j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    apply sub_eq_zero.mp
    exact abs_nonpos_iff.mp (show |(x-y) i| ≤ 0 by linarith only [h, hi])
  obtain ⟨u, hu⟩ := unit
  let X : Matrix ι ι ℝ := ↑u⁻¹
  have hx : X * W = 1 := by rw [← hu]; exact u.inv_val
  have hx' : W * X = 1 := by rw [← hu]; exact u.val_inv
  refine ⟨X, hx, hx', ?_⟩
  have paso : X = D + X * defectoMatriz W D := by
    rw [defectoMatriz, mul_sub, mul_one, ← mul_assoc, hx, one_mul, add_comm, sub_add_cancel]
  intro i
  have cota : (∑ j, |X i j|) ≤ d + (∑ j, |X i j|) * (1/2) := by
    calc
      _ = ∑ j, |D i j + (X * defectoMatriz W D) i j| := by
        conv_lhs => rw [paso]
        simp only [Matrix.add_apply]
      _ ≤ ∑ j, (|D i j| + |(X * defectoMatriz W D) i j|) :=
        sum_le_sum (fun _ _ => abs_add_le _ _)
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (hd i) (contraccionFila ht (X i))
  linarith only [cota]

/-- La misma contracción, ahora en la transpuesta, controla las
columnas del aproximante uniformemente en el número de potencias. -/
theorem columnaSerie : LeyColumnaSerie := by
  intro ι _ _ V D d hd hD hT p
  let T := defectoMatriz V D
  have ht : Filas Tᵀ (1/2) := hT
  have paso (k : ℕ) : aproximanteMatriz V D (k+1) = D + aproximanteMatriz V D k * T := by
    unfold aproximanteMatriz
    rw [sum_range_succ', mul_add, pow_zero, mul_one, add_comm, mul_assoc, sum_mul]
    simp only [T, pow_succ]
  induction p with
  | zero =>
    intro j
    simpa [aproximanteMatriz] using (hD j).trans (show d ≤ 2*d by linarith only [hd])
  | succ p ih =>
    intro j
    let A := aproximanteMatriz V D p
    have hA : Filas Aᵀ (2*d) := ih
    have prod : (∑ i, |(A*T) i j|) ≤ d := by
      have h := contraccionFila hA (Tᵀ j)
      change (∑ i, |(Tᵀ * Aᵀ) j i|) ≤ (∑ i, |Tᵀ j i|) * (2*d) at h
      rw [← Matrix.transpose_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (ht j) (by positivity : 0 ≤ 2*d)).trans_eq
        (by ring))
    rw [paso]
    simp only [Matrix.add_apply]
    calc
      _ ≤ ∑ i, (|D i j| + |(A*T) i j|) := sum_le_sum (fun _ _ => abs_add_le _ _)
      _ ≤ _ := by
        rw [sum_add_distrib, two_mul]
        exact add_le_add (hD j) prod

/-- Los datos necesarios para la estimación escalada se obtienen a
partir de la cuadratura y las perturbaciones de las dos matrices. -/
theorem inversaMalla : LeyInversaMalla := by
  intro ι _ _ H J W V h M C R m hr hw hv hsmall p e he
  obtain ⟨hD, hcol, hTW, _⟩ := defectoDoble m hr hw
  have hTV := (defectoDoble m hr hv).2.2.1
  obtain ⟨X, hx, hx', hX⟩ := inversionFinita hD (fun i => (hTW.2.1 i).trans hsmall)
  have hd : 0 ≤ costeD M := by
    have hm := m.mayor
    unfold costeD
    positivity
  have hser := columnaSerie hd hcol (fun j => (hTV.2.2 j).trans hsmall) p
  refine ⟨X, hx, hx', hX, ?_⟩
  have datos : DatosInversa X W V (pasoInv h J) p (costeT M C R) (6*costeT M C R)
      (2*costeD M) e (2*costeD M) h := ⟨hx, hTV.1, hTV.2.1, hX, he, hser⟩
  exact inversaEscalada datos m.positivo

end ReinasGanancia
