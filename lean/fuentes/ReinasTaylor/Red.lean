import ReinasTaylor.EnunciadosRed
import ReinasTaylor.Taylor

namespace ReinasTaylor
open ReinasExistencia Finset

/-- El grado total s agrupa el peso de índice j y la potencia de Taylor
de grado s-j. La división auxiliar por n desplaza el primer grado a uno. -/
theorem reagrupar : LeyReagrupar := by
  intro p n F w x z hn
  let A : ℕ → ℕ → ℕ → ℝ := fun j k _ =>
    w (j-1) * z^k / (Nat.factorial k : ℝ) * F (j-1+k) x
  have filaExt (j : ℕ) : sumaMalla (A (j+1)) (p-j) n =
      w j * poli F j (p-j) x (x + z/(n:ℝ)) := by
    unfold sumaMalla poli
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k _
    simp only [A, Nat.add_sub_cancel, add_sub_cancel_left, div_pow]
    ring
  have tri : evalExt F p n w x (x + z/(n:ℝ)) / n = Triangulo A (p+1) n := by
    unfold evalExt aplica Triangulo
    rw [sum_div, Nat.add_sub_cancel]
    refine sum_congr rfl ?_
    intro j _
    rw [filaExt, pow_succ, div_div]
  have diag (s : ℕ) : Diagonal A (s+1) n = extremo F w x z s := by
    unfold Diagonal extremo
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    simp only [A, Nat.add_sub_cancel, show j + (s-j) = s by omega]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (div_left_inj' hn'.ne').mp
  rw [tri, identidadDiagonal]
  unfold ReinasAnaliticas.parcial
  rw [sum_div]
  refine sum_congr rfl ?_
  intro s _
  rw [diag, pow_succ, div_div]

/-- Incluir el último punto de la red modifica solo el peso de grado uno. -/
theorem ultimo : LeyUltimo := by
  intro p n w Z hp
  unfold aplica agrega
  simp only [add_mul, add_div, sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (Nat.lt_succ_of_le hp))]
  · simp
  · intro j _ hj
    simp [hj]

/-- Se combinan el error de Euler en las m celdas y los dos errores
de sustituir las muestras de los extremos por sus polinomios. -/
theorem cierreCon (hb : LeyEvalExt) : LeyCierreExtremos := by
  intro p n m a b M F w hF hw hp hn t hat htb ha hb'
  have htr : t ≤ t + (m:ℝ)/n := le_add_of_nonneg_right (by positivity)
  have hab := hat.trans (htr.trans htb)
  have izq := hb hF hn w a ⟨le_rfl, hab⟩ t ⟨hat, htr.trans htb⟩ ha
  have der := hb hF hn (agrega w) b ⟨hab, le_rfl⟩ (t + (m:ℝ)/n) ⟨hat.trans htr, htb⟩ hb'
  rw [ultimo p n w _ hp] at der
  have medio := eulerFinita (muestras F t n) hw hn (taylorLocal hF.1 hn t hat htb)
  simp only [muestras, Nat.cast_zero, zero_div, add_zero] at medio
  have dif : aplica p n w (fun j => F j (t + (m:ℝ)/n) - F j t) =
      aplica p n w (fun j => F j (t + (m:ℝ)/n)) - aplica p n w (fun j => F j t) := by
    simp only [aplica, mul_sub, sub_div, sum_sub_distrib]
  rw [dif] at medio
  have combina {A B C X Y Z P Q R : ℝ} (h₁ : |A - (B-C)| ≤ P)
      (h₂ : |B+X-Y| ≤ Q) (h₃ : |C-Z| ≤ R) :
      |A+X - (Y-Z)| ≤ P+Q+R := by
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  rw [sum_range_succ, add_div]
  exact (combina medio der izq).trans_eq (by ring)

end ReinasTaylor
