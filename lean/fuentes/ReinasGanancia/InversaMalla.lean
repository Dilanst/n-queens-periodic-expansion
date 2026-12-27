import ReinasGanancia.EnunciadosInversaMalla
import ReinasGanancia.Inversa

namespace ReinasGanancia
open ReinasExistencia Finset

theorem muestreoInv : LeyMuestreoInv := by
  intro ι α E _ _ _ N R e h M C hs hh ht hm hc hj hq
  have par := (caras N hs).2.2.2
  refine ⟨hh, ht, hm, hc, hj, fun i j => N.simH (e i) (e j),
    fun i j => (par (e i) (e j)).1, ?_⟩
  intro i j
  have eq := (par (e i) (e j)).2.1
  have eh : N.J (e i) (e j) + N.H (e i) (e j) = -N.q (N.c (e i)) (-(N.L (N.c (e j)))) :=
    eq_neg_of_add_eq_zero_left eq
  rw [Matrix.mul_apply]
  simp only [muestraInv, Matrix.of_apply, eh, ← sub_eq_add_neg]
  exact hq i j

/-- La simetría da el producto en sentido inverso antes de perturbar W.
La perturbación puede ser asimétrica y solo se acota por filas. -/
theorem defectoDoble : LeyDefectoDoble := by
  intro ι _ _ H J W h M C R m hr hw
  have hh := m.positivo
  have hm := m.mayor
  let D := pasoInv h J
  let V := pasoInv h H
  have simD (i j : ι) : D i j = D j i := by
    by_cases hij : i = j
    · rw [hij]
    · simp [D, pasoInv, Matrix.one_apply, hij, Ne.symm hij, m.simJ i j]
  have simV (i j : ι) : V i j = V j i := by
    by_cases hij : i = j
    · rw [hij]
    · simp [V, pasoInv, Matrix.one_apply, hij, Ne.symm hij, m.simH i j]
  have hD : Filas D (costeD M) := by
    intro i
    calc
      _ ≤ ∑ j : ι, (|(1 : Matrix ι ι ℝ) i j| + h*M) := by
        refine sum_le_sum ?_
        intro j _
        change |(1 : Matrix ι ι ℝ) i j + h * J i j| ≤ _
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_pos hh]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.cota i j) hh.le)
      _ = 1 + (Fintype.card ι:ℝ) * h * M := by
        rw [sum_add_distrib, mul_assoc]
        simp [Matrix.one_apply, apply_ite abs]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right m.tam hm)
  have hDc : Columnas D (costeD M) := by
    intro j
    exact (sum_congr rfl (fun i _ => congrArg abs (simD i j))).trans_le (hD j)
  have ena {A : Matrix ι ι ℝ} {B : ℝ} (ha : Filas A B) : Entradas A B := by
    intro i j
    exact (single_le_sum (f := fun k => |A i k|) (fun k _ => abs_nonneg _) (mem_univ j)).trans (ha i)
  have hbase : Entradas (1 - V * D) (C*h^2) := by
    intro i j
    have eq : ((1 : Matrix ι ι ℝ) - V * D) i j =
        -(h * (h*(H*J) i j + (J i j + H i j))) := by
      unfold D V pasoInv
      rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [eq, abs_neg, abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (m.cuadratura i j) hh.le).trans_eq (by ring)
  have rev : Entradas (1 - D * V) (C*h^2) := by
    intro i j
    have e : (D * V) i j = (V * D) j i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact sum_congr rfl (fun k _ => by rw [simD i k, simV k j, mul_comm])
    have e1 : (1 : Matrix ι ι ℝ) i j = (1 : Matrix ι ι ℝ) j i := by
      simp [Matrix.one_apply, eq_comm]
    rw [Matrix.sub_apply, e, e1, ← Matrix.sub_apply]
    exact hbase j i
  have hpert {A B : Matrix ι ι ℝ} (ha : Entradas A (C*h^2))
      (hb : Entradas B (R*h^2*costeD M)) : Entradas (A-B) (costeT M C R*h^2) := by
    intro i j
    rw [Matrix.sub_apply, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact (add_le_add (ha i j) (hb i j)).trans_eq (by unfold costeT; ring)
  have h1 : Entradas (defectoMatriz W D) (costeT M C R*h^2) := by
    rw [show defectoMatriz W D = (1 - V*D) - (W-V)*D by
      rw [defectoMatriz, sub_mul, sub_sub_sub_cancel_right]]
    exact hpert hbase (productoFila hw (ena hD))
  have h2 : Entradas (defectoMatriz D W) (costeT M C R*h^2) := by
    rw [show defectoMatriz D W = (1 - D*V) - D*(W-V) by
      rw [defectoMatriz, mul_sub, sub_sub_sub_cancel_right]]
    apply hpert rev
    rw [mul_comm (R*h^2)]
    exact productoFila hD (ena hw)
  have ha : 0 ≤ costeT M C R := by
    have hc := m.coste
    unfold costeT costeD
    positivity
  have total (v : ι → ℝ) (hv : ∀ j, |v j| ≤ costeT M C R*h^2) :
      (∑ j, |v j|) ≤ 6*costeT M C R*h := by
    calc
      _ ≤ ∑ _j : ι, costeT M C R*h^2 := sum_le_sum (fun j _ => hv j)
      _ = ((Fintype.card ι:ℝ)*h)*costeT M C R*h := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m.tam ha) hh.le
  have control {T : Matrix ι ι ℝ} (ht : Entradas T (costeT M C R*h^2)) :
      ControlDefecto T (costeT M C R) h :=
    ⟨ht, fun i => total (T i) (ht i), fun j => total (fun i => T i j) (fun i => ht i j)⟩
  exact ⟨hD, hDc, control h1, control h2⟩

end ReinasGanancia
