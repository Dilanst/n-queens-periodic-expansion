import ReinasExistencia.EnunciadosRama
import ReinasExistencia.CancelaEuler
import ReinasExistencia.PesosEuler

namespace ReinasExistencia
open Finset

/-- El cálculo de la celda usa la cancelación algebraica antes de
acotar el residuo. La desigualdad triangular solo afecta al resto. -/
theorem celdaConCancelacion (hc : LeyCancelaEuler) : LeyErrorCelda := by
  intro p n w C F Z hw hn h
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← hc hw hn F]
  unfold aplica carga
  rw [← sum_sub_distrib, sum_mul, sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun j hj => ?_)
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (pow_pos hx j)]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h j le) (abs_nonneg _)) (pow_pos hx j).le).trans
  rw [← mul_div_assoc, div_div, ← pow_add, show p-j+1+j = p+1 by omega]

theorem sumaDeCeldas (he : LeyErrorCelda) : LeyEulerFinita := by
  intro p n m w C F hw hn h
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  let Z := fun (i j : ℕ) => (n:ℝ) * (F (i+1) j - F i j)
  have telescopio :
      ∑ i ∈ range m, aplica p n w (Z i) =
      (n:ℝ) * aplica p n w (fun j => F m j - F 0 j) := by
    unfold aplica
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    unfold Z
    rw [← sum_div, ← mul_sum, ← mul_sum, sum_range_sub (fun i => F i j)]
    ring
  have ident :
      (∑ i ∈ range m, F i 1) / (n:ℝ) - aplica p n w (fun j => F m j - F 0 j) =
        (∑ i ∈ range m, (F i 1 - aplica p n w (Z i))) / (n:ℝ) := by
    rw [sum_sub_distrib, telescopio, sub_div, mul_div_cancel_left₀ _ hx.ne']
  rw [ident, abs_div, abs_of_pos hx]
  have tot := calc
    |∑ i ∈ range m, (F i 1 - aplica p n w (Z i))| ≤
        ∑ i ∈ range m, |F i 1 - aplica p n w (Z i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range m, (carga p w * C / (n:ℝ)^(p+1)) := by
      refine sum_le_sum (fun i hi => ?_)
      rw [abs_sub_comm]
      exact he (F i) (Z i) hw hn (h i (mem_range.mp hi))
    _ = (m:ℝ) * (carga p w * C / (n:ℝ)^(p+1)) := by simp
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right tot hx.le

theorem escalarArbol : LeyEscalarArbol := by
  intro d p f h
  induction h with
  | @hoja p f h =>
    intro t
    obtain ⟨q,hq,hf⟩ := h
    exact Arbol.hoja ⟨q,hq,fun n => congrArg (fun z => t*z) (hf n)⟩
  | @paso d p f g h _ ih =>
    intro t
    obtain ⟨C,N,hC,hN⟩ := h
    refine Arbol.paso (fun j n => t*g j n) ⟨|t| * C,N,by positivity,?_⟩ (fun j hj => ih j hj t)
    intro n hn hp
    have eq : sumaMalla (fun j n => t*g j n) p n = t * sumaMalla g p n := by
      unfold sumaMalla
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => mul_div_assoc _ _ _)
    dsimp only
    rw [eq, ← mul_sub, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hN n hn hp) (abs_nonneg t)

theorem ramaConPesos (hp : LeyPesosEuler) (he : LeyEulerFinita) : LeyEulerRama := by
  intro d p N m L C F hL hC h hj
  obtain ⟨w,hw⟩ := hp p
  have hpos : 0 ≤ carga p w := sum_nonneg (fun _ _ => abs_nonneg _)
  refine Arbol.paso (fun j n => w j * (F n (m n) j - F n 0 j))
    ⟨L*(carga p w * C),N,by positivity,?_⟩ (fun j h' => escalarArbol (hj j h') (w j))
  intro n hn hn'
  obtain ⟨hm,ht⟩ := h n hn hn'
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn'
  apply (he (F n) hw hn' ht).trans
  rw [mul_div_assoc L]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mpr hm) (by positivity)

theorem errorCelda : LeyErrorCelda := celdaConCancelacion cancelaEuler

theorem eulerFinita : LeyEulerFinita := sumaDeCeldas errorCelda

theorem eulerRama : LeyEulerRama := ramaConPesos pesosEuler eulerFinita

theorem eulerMalla : LeyEulerMalla := eulerRama 0

end ReinasExistencia
