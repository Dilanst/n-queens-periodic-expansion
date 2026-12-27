import ReinasFormulas.PalabrasRed

/-! # Palabras de eslabones de cruces como sumas en cadenas de casillas

Un paso es una casilla con sus familias de entrada y de salida. La matriz de un eslabón de cruces es U D V: V y
U dicen por qué línea se sale y se entra en cada paso y D es diagonal. Al multiplicar varias, U pasa de un lado
al otro y queda un producto de matrices entre pasos, D (V U), donde V U vale uno si la línea de salida del
primero es la de entrada del segundo. Ese producto se desarrolla en caminos de pasos, que son las cadenas de
`PalabrasRed`. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasExistencia (Plano)
noncomputable section
open scoped Classical

/-! ## 1. Caminos en un producto de matrices -/

/-- Una suma doble contra un producto de j matrices es una suma en los caminos de j + 1 puntos. -/
theorem pb_camino {Q : Type} [Fintype Q] [DecidableEq Q] : ∀ (j : ℕ) (M : Fin j → Matrix Q Q ℝ) (K : Q → Q → ℝ),
    ∑ a, ∑ b, (List.ofFn M).prod a b * K a b =
      ∑ q : Fin (j+1) → Q, (∏ i : Fin j, M i (q i.castSucc) (q i.succ)) * K (q 0) (q (Fin.last j)) := by
  intro j
  induction j with
  | zero =>
    intro M K
    simp only [List.ofFn_zero,List.prod_nil,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
      if_true,univ_eq_empty,prod_empty]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Q) _ _ fun q => rfl).symm
  | succ j ih =>
    intro M K
    have l : ∑ a, ∑ b, (List.ofFn M).prod a b * K a b =
        ∑ c, ∑ b, (List.ofFn fun i => M i.succ).prod c b * ∑ a, M 0 a c * K a b := by
      simp only [List.ofFn_succ,List.prod_cons,Matrix.mul_apply,sum_mul,mul_sum]
      calc ∑ a, ∑ b, ∑ c, M 0 a c * (List.ofFn fun i => M i.succ).prod c b * K a b
          = ∑ a, ∑ c, ∑ b, M 0 a c * (List.ofFn fun i => M i.succ).prod c b * K a b :=
            sum_congr rfl fun a _ => sum_comm
        _ = ∑ c, ∑ a, ∑ b, M 0 a c * (List.ofFn fun i => M i.succ).prod c b * K a b := sum_comm
        _ = ∑ c, ∑ b, ∑ a, M 0 a c * (List.ofFn fun i => M i.succ).prod c b * K a b :=
            sum_congr rfl fun c _ => sum_comm
        _ = _ := sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    rw [l,ih (fun i => M i.succ) fun c b => ∑ a, M 0 a c * K a b,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (j+2) => Q) _ _ fun _ => rfl,Fintype.sum_prod_type,
      sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ (n := j)]
    change _ = (M 0 a (q 0) * ∏ i : Fin j, M i.succ (q i.castSucc) (q i.succ)) * K a (q (Fin.last j))
    ring

/-! ## 2. Un eslabón de cruces entre pasos -/

/-- La tabla de un eslabón; cero si es el proyector. -/
def pb_tab (e : Eslabon) : ∀ n, Fin n → Fin n → ℝ := e.tabla.getD fun _ _ _ => 0

/-- Lo que lee un paso: el vector del eslabón en la línea de entrada, por la tabla en la casilla. -/
def pb_A (e : Eslabon) (F _G : Fam) : ∀ n, Fin n → Fin n → ℝ :=
  fun n i j => e.m n (ma_Lin n F (i,j)) * pb_tab e n i j

theorem pb_A_muestra {e : Eslabon} (h : EslabonMuestra e) (hs : e.tabla ≠ none) (F G : Fam) :
    MuestraTabla (pb_A e F G) := by
  obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp hs
  have k : pb_tab e = T := by simp [pb_tab,hT]
  have := h.2 T hT
  rw [← k] at this
  exact (h.1.lee F).por this

/-- La línea de entrada de cada paso. -/
def pb_U (n : ℕ) : Matrix (LinFis n) (pb_Paso n) ℝ := Matrix.of fun l q => delta l.val (lineaC n q.2.1 q.1)

/-- La línea de salida de cada paso. -/
def pb_V (n : ℕ) : Matrix (pb_Paso n) (LinFis n) ℝ := Matrix.of fun q l => delta l.val (lineaC n q.2.2 q.1)

/-- El peso del eslabón en cada paso. -/
def pb_D (e : Eslabon) (n : ℕ) : Matrix (pb_Paso n) (pb_Paso n) ℝ :=
  Matrix.diagonal fun q => (1/(n:ℝ)) * pb_W (pb_A e) n q

/-- Sumar en las líneas contra la de una casilla es leer en ella. -/
theorem pb_unaLinea {n : ℕ} (F : Fam) (c : Fin n × Fin n) (f : LinFis n → ℝ) :
    ∑ l : LinFis n, delta l.val (lineaC n F c) * f l = f (ma_Lin n F c) := by
  rw [sum_eq_single (ma_Lin n F c)]
  · rw [show delta (ma_Lin n F c).val (lineaC n F c) = 1 from if_pos rfl,one_mul]
  · intro l _ hl
    rw [show delta l.val (lineaC n F c) = 0 from if_neg fun k => hl (Subtype.ext k),zero_mul]
  · simp

theorem pb_VU {n : ℕ} (q q' : pb_Paso n) : (pb_V n * pb_U n) q q' = pb_J n q q' := by
  rw [Matrix.mul_apply]
  exact pb_unaLinea q.2.2 q.1 fun l => delta l.val (lineaC n q'.2.1 q'.1)

theorem pb_matriz {e : Eslabon} (hs : e.tabla ≠ none) (n : ℕ) : e.matriz n = pb_U n * pb_D e n * pb_V n := by
  obtain ⟨m,t⟩ := e
  cases t with
  | none => exact absurd rfl hs
  | some T =>
    ext a b
    simp only [Eslabon.matriz,Matrix.diagonal_mul,Matrix.of_apply,pb_D]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,pb_U,pb_V,Matrix.of_apply]
    rw [Fintype.sum_prod_type_right,sum_eq_single (a.val.1,b.val.1)]
    · unfold cruceFis
      by_cases h : a.val.1 = b.val.1
      · rw [if_pos h,mul_zero]
        exact (sum_eq_zero fun c _ => by rw [show pb_W _ n (c,a.val.1,b.val.1) = 0 from if_pos h]; ring).symm
      · rw [if_neg h,mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [show pb_W (pb_A ⟨m,some T⟩) n (c,a.val.1,b.val.1) = m n (ma_Lin n a.val.1 c) * T n c.1 c.2 from
          if_neg h]
        by_cases k : a.val = lineaC n a.val.1 c
        · rw [show ma_Lin n a.val.1 c = a from Subtype.ext k.symm]; ring
        · rw [show delta a.val (lineaC n a.val.1 c) = 0 from if_neg k]; ring
    · rintro ⟨F,G⟩ _ h
      refine sum_eq_zero fun c _ => ?_
      by_cases k : a.val.1 = F
      · have k' : b.val.1 ≠ G := fun k' => h (by rw [← k,← k'])
        rw [show delta b.val (lineaC n (c,F,G).2.2 (c,F,G).1) = 0 from if_neg fun j => k' (congrArg Prod.fst j),
          mul_zero]
      · rw [show delta a.val (lineaC n (c,F,G).2.1 (c,F,G).1) = 0 from if_neg fun j => k (congrArg Prod.fst j),
          zero_mul,zero_mul]
    · simp

/-- Un eslabón visto entre pasos. -/
def pb_N (e : Eslabon) (n : ℕ) : Matrix (pb_Paso n) (pb_Paso n) ℝ := pb_D e n * (pb_V n * pb_U n)

theorem pb_N_en (e : Eslabon) {n : ℕ} (q q' : pb_Paso n) :
    pb_N e n q q' = (1/(n:ℝ)) * pb_W (pb_A e) n q * pb_J n q q' := by
  rw [pb_N,pb_D,Matrix.diagonal_mul,pb_VU]

/-- La entrada pasa de la izquierda de la palabra a su derecha. -/
theorem pb_pasa {w : List Eslabon} (hs : ∀ e ∈ w, e.tabla ≠ none) (n : ℕ) :
    (w.map fun e => e.matriz n).prod * pb_U n = pb_U n * (w.map fun e => pb_N e n).prod := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,Matrix.mul_assoc,
      ih fun e' h => hs e' (List.mem_cons_of_mem _ h),pb_matriz (hs e List.mem_cons_self),pb_N]
    simp only [Matrix.mul_assoc]

/-- El producto de una palabra entre pasos, sumado contra un núcleo de los extremos. -/
theorem pb_desarrolla (w : List Eslabon) (n : ℕ) (K : pb_Paso n → pb_Paso n → ℝ) :
    ∑ a, ∑ b, (w.map fun e => pb_N e n).prod a b * K a b = (1/(n:ℝ))^w.length *
      ∑ q : Fin (w.length+1) → pb_Paso n, ((∏ i : Fin w.length, pb_W (pb_A (w.get i)) n (q i.castSucc)) *
        ∏ i : Fin w.length, pb_J n (q i.castSucc) (q i.succ)) * K (q 0) (q (Fin.last _)) := by
  have e : (w.map fun e => pb_N e n) = List.ofFn fun i : Fin w.length => pb_N (w.get i) n :=
    (List.ofFn_getElem_eq_map w fun e => pb_N e n).symm
  rw [e,pb_camino,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [pb_N_en,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

end
end ReinasTercero
#print axioms ReinasTercero.pb_desarrolla
#print axioms ReinasTercero.pb_pasa
