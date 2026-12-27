import ReinasExistencia.EnunciadosFibras
import ReinasExistencia.Diagonal

namespace ReinasExistencia
open Finset

theorem fibras : LeyFibras := by
  intro ι S d p N C L F G hC _ hL hf n hn hp
  have hx : 0 < (n:ℝ) := by exact_mod_cast hp
  have hd := pow_pos hx d
  have ident :
      normalizada S d F n - sumaMalla (fun a => normalizada S d (G a)) p n =
      (∑ i ∈ S n, (F n i - ∑ a ∈ range (p+1), G a n i / (n:ℝ)^a)) / (n:ℝ)^d := by
    unfold normalizada sumaMalla
    rw [sum_sub_distrib, sub_div, sum_comm (s := S n) (t := range (p+1))]
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun i _ => ?_))
    ring
  rw [ident, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ ∑ i ∈ S n, |F n i - ∑ a ∈ range (p+1), G a n i / (n:ℝ)^a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S n, C/(n:ℝ)^(p+1) := sum_le_sum (hf n hn hp)
    _ = ((S n).card:ℝ)*(C/(n:ℝ)^(p+1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ L*(n:ℝ)^d*(C/(n:ℝ)^(p+1)) :=
      mul_le_mul_of_nonneg_right (hL n hn hp) (by positivity)
    _ = _ := by ring

theorem nodo : LeyNodo := by
  intro ι S d p N C L F G hC hL hc hf hijos
  exact Arbol.paso (fun a => normalizada S d (G a))
    ⟨L*C,N,mul_nonneg hL hC,fibras S d p N C L F G hC hL hc hf⟩ hijos

noncomputable def pliegue (a : ℕ → ℕ → ℕ → ℝ) (i n : ℕ) : ℝ :=
  ∑ j ∈ range (i+1), a j (i-j) n

/-- La misma identidad triangular, desplazada un grado para admitir el
término constante al eliminar una coordenada. -/
private theorem pliega (a : ℕ → ℕ → ℕ → ℝ) (p n : ℕ) (hp : 0 < n) :
    (∑ i ∈ range (p+1), sumaMalla (a i) (p-i) n / (n:ℝ)^i) =
      sumaMalla (pliegue a) p n := by
  let A : ℕ → ℕ → ℕ → ℝ := fun j => a (j-1)
  have hx : 0 < (n:ℝ) := by exact_mod_cast hp
  have id := congrArg (fun z : ℝ => z * (n:ℝ)) (identidadDiagonal A (p+1) n)
  have shift (z : ℝ) (i : ℕ) : z / (n:ℝ)^(i+1) * n = z / (n:ℝ)^i := by
    rw [pow_succ, ← div_div, div_mul_cancel₀ _ hx.ne']
  simp only [Triangulo, ReinasAnaliticas.parcial, sum_mul, shift, A, Nat.add_sub_cancel] at id
  unfold sumaMalla pliegue
  simpa only [sumaMalla, Diagonal, A, Nat.add_sub_cancel] using id

theorem arbol : LeyArbol := by
  intro d p f h
  induction h with
  | @hoja p f h =>
    refine ⟨fun i n => if i = 0 then f n else 0, ?_, 0, 0, le_rfl, ?_⟩
    · intro i _
      by_cases he : i = 0
      · simpa only [he, if_true] using h
      · exact ⟨1,by decide,by intro n; simp [he]⟩
    · intro n _ _
      simp [sumaMalla, ite_div]
  | @paso d p f g aprox _ ih =>
    have ha : ∀ i : ℕ, ∃ a, i ≤ p → Corte (g i) a (p-i) := by
      intro i
      by_cases hi : i ≤ p
      · obtain ⟨a,h⟩ := ih i hi
        exact ⟨a, fun _ => h⟩
      · exact ⟨fun _ _ => 0, fun h => (hi h).elim⟩
    choose a ha' using ha
    refine ⟨pliegue a, ?_, ?_⟩
    · intro i hip
      apply sumaCiclica (range (i+1)) (fun j => a j (i-j))
      intro j hj
      have := mem_range.mp hj
      exact (ha' j (by omega)).1 _ (by omega)
    · let e := fun i n => (g i n - sumaMalla (a i) (p-i) n) / (n:ℝ)^i
      have he : ∀ i ∈ range (p+1), ErrorO (p+1) (e i) := by
        intro i hi
        have hip := mem_range.mp hi
        have hh := desplazar (ha' i (by omega)).2 i
        rw [show p-i+1+i = p+1 by omega] at hh
        exact hh
      obtain ⟨C,N,hC,hN⟩ := sumarError aprox (finitosErrores (range (p+1)) e he)
      refine ⟨C,N,hC,?_⟩
      intro n hn hp
      have hi := hN n hn hp
      simp only [e, sub_div, sum_sub_distrib, pliega a p n hp] at hi
      change |f n - sumaMalla g p n + (sumaMalla g p n - sumaMalla (pliegue a) p n)| ≤ _ at hi
      rw [sub_add_sub_cancel] at hi
      exact hi

theorem eliminacion : LeyEliminacion := by
  intro u hu j hj p
  obtain ⟨_,h⟩ := hu j hj p
  exact arbol h

end ReinasExistencia
