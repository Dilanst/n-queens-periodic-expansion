import ReinasOperador.EnunciadosCampo
import ReinasGanancia.InversaEstable

namespace ReinasOperador
open ReinasGanancia ReinasExistencia Finset
open scoped Matrix

theorem pasoProducto : LeyCompone := by
  intro ι _ _ h A B
  unfold pasoInv compone encadena
  simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

theorem pasoSerie : LeySerie := by
  intro ι _ _ h U p
  induction p with
  | zero => simp [serie,pasoInv]
  | succ p ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum,ih,serie,pasoInv,pasoInv,encadena]
    simp only [mul_add, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel

theorem pasoRegular : LeyRegular := by
  intro ι _ _ h E G J p
  have eq : defectoMatriz (pasoInv h G) (pasoInv h J) = h • (-(compone h G J)) := by
    rw [defectoMatriz,pasoProducto,pasoInv,smul_neg]; abel
  rw [aproximanteMatriz,eq,pasoSerie,pasoProducto,campo,regular,pasoInv,pasoInv,smul_sub]
  abel

theorem aproximacionCampo : LeyCampo := by
  intro ι _ _ H J W G h M C R hm hr hw hg hc p e he
  obtain ⟨X,hx,hy,hrx,err⟩ := inversaMalla hm hr hw hg hc p e he
  refine ⟨X,hx,hy,hrx,?_⟩
  intro E i j
  have hr0 := congrArg (fun A : Matrix ι ι ℝ => A i j) (pasoRegular h E G J p)
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hr0
  have heq : (pasoInv h E - X) i j / h - campo h E G J p i j =
      -((X - aproximanteMatriz (pasoInv h G) (pasoInv h J) p) i j / h) := by
    simp only [Matrix.sub_apply]
    have hn := hm.positivo.ne'
    field_simp
    linarith
  rw [heq,abs_neg]
  exact err i j

end ReinasOperador
