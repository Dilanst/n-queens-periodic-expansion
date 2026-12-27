import ReinasFormulas.PalabrasMatriz

/-! # Las trazas de palabras de eslabones muestreados tienen límite con error o(1/n)

Sin proyectores, la traza de una palabra de k eslabones es una suma en polígonos cerrados de k casillas. Con
algún proyector, la palabra se corta por él: como es de rango uno, la traza es el valor de una palabra abierta
entre los dos extremos ω, y el valor de una palabra abierta con un proyector es el producto de los de sus dos
partes. Una palabra abierta sin proyectores es una suma en cadenas abiertas de casillas, y la vacía, una media
en casillas. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasExistencia (Plano)
noncomputable section
open scoped Classical

/-! ## 1. Palabras sin proyectores, cerradas -/

/-- Los eslabones de una palabra no vacía, del primero al último. -/
def pb_todos (u : List Eslabon) (e : Eslabon) : Fin (u.length+1) → Eslabon :=
  Fin.snoc (α := fun _ => Eslabon) (fun i => u.get i) e

theorem pb_todos_en (u : List Eslabon) (e : Eslabon) (i : Fin u.length) : pb_todos u e i.castSucc = u.get i :=
  Fin.snoc_castSucc (α := fun _ => Eslabon) _ _ _

theorem pb_todos_fin (u : List Eslabon) (e : Eslabon) : pb_todos u e (Fin.last _) = e :=
  Fin.snoc_last (α := fun _ => Eslabon) _ _

/-- El siguiente en un polígono: después de la última casilla viene la primera. -/
def pb_sigue (k : ℕ) : Fin (k+1) → Fin (k+1) := Fin.snoc (α := fun _ => Fin (k+1)) (fun i => i.succ) 0

/-- La traza de una palabra de k eslabones sin proyectores es una suma en polígonos cerrados de k casillas y k
uniones, con el exponente k. -/
theorem pb_cerrada {w : List Eslabon} (hw : w ≠ []) (h : ∀ e ∈ w, EslabonMuestra e)
    (hs : ∀ e ∈ w, e.tabla ≠ none) : ∃ t, Plano (fun n => Matrix.trace (w.map fun e => e.matriz n).prod) t := by
  obtain ⟨u,e,rfl⟩ : ∃ u e, w = u ++ [e] := ⟨w.dropLast,w.getLast hw,(List.dropLast_append_getLast hw).symm⟩
  have hA (v : Fin (u.length+1)) (F G : Fam) : MuestraTabla (pb_A (pb_todos u e v) F G) := by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · rw [pb_todos_fin]
      exact pb_A_muestra (h e (by simp)) (hs e (by simp)) F G
    · rw [pb_todos_en]
      have k : u.get i ∈ u ++ [e] := List.mem_append_left _ (List.get_mem u i)
      exact pb_A_muestra (h _ k) (hs _ k) F G
  obtain ⟨τ,hτ⟩ := pb_pasos (c := u.length+1) (m := u.length+1) (s := id) (t := pb_sigue u.length) (by omega)
    Function.injective_id hA fun _ => 1
  refine ⟨τ,fc_plano_congr (fun n _ => ?_) hτ⟩
  have hu : ∀ e' ∈ u, e'.tabla ≠ none := fun e' k => hs e' (List.mem_append_left _ k)
  have tr : Matrix.trace ((u ++ [e]).map fun e => e.matriz n).prod =
      ∑ a, ∑ b, (u.map fun e => pb_N e n).prod a b * pb_N e n b a := by
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,pb_matriz (hs e (by simp)) n,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,pb_pasa hu n,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc]
    rfl
  rw [tr,pb_desarrolla u n fun a b => pb_N e n b a,show 2*(u.length+1) - (u.length+1) = u.length+1 by omega,
    pow_succ,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp only [pb_todos_en,pb_todos_fin,pb_sigue,Fin.snoc_castSucc,Fin.snoc_last,id,pb_N_en]
  ring

/-! ## 2. Palabras abiertas -/

/-- El vector ω: 1 en las filas, −1 en las columnas y 0 en las oblicuas. -/
def pb_om (n : ℕ) (l : LinFis n) : ℝ := signoAx l.val.1

/-- El valor de una palabra abierta: ωᵀ · palabra · diag(m) ω, con el factor 1/(2n) de un proyector. -/
def pb_S (w : List Eslabon) (m : ∀ n, LinFis n → ℝ) (n : ℕ) : ℝ :=
  (1/(2*(n:ℝ))) * dotProduct (pb_om n)
    ((w.map fun e : Eslabon => e.matriz n).prod.mulVec fun l => m n l * pb_om n l)

/-- Una palabra abierta de k ≥ 1 eslabones sin proyectores es una suma en cadenas abiertas de k casillas y
k − 1 uniones, con el exponente k + 1. -/
theorem pb_abierta {w : List Eslabon} (hw : w ≠ []) (h : ∀ e ∈ w, EslabonMuestra e)
    (hs : ∀ e ∈ w, e.tabla ≠ none) {m : ∀ n, LinFis n → ℝ} (hm : MuestraLinea m) :
    ∃ t, Plano (pb_S w m) t := by
  obtain ⟨u,e,rfl⟩ : ∃ u e, w = u ++ [e] := ⟨w.dropLast,w.getLast hw,(List.dropLast_append_getLast hw).symm⟩
  have hu : ∀ e' ∈ u, e'.tabla ≠ none := fun e' k => hs e' (List.mem_append_left _ k)
  let B : Fam → Fam → ∀ n, Fin n → Fin n → ℝ := fun F G n i j => pb_A e F G n i j * m n (ma_Lin n G (i,j))
  let A : Fin (u.length+1) → Fam → Fam → ∀ n, Fin n → Fin n → ℝ :=
    Fin.snoc (α := fun _ => Fam → Fam → ∀ n, Fin n → Fin n → ℝ) (fun i => pb_A (u.get i)) B
  have Ae (i : Fin u.length) : A i.castSucc = pb_A (u.get i) :=
    Fin.snoc_castSucc (α := fun _ => Fam → Fam → ∀ n, Fin n → Fin n → ℝ) _ _ _
  have Af : A (Fin.last _) = B := Fin.snoc_last (α := fun _ => Fam → Fam → ∀ n, Fin n → Fin n → ℝ) _ _
  have hA (v : Fin (u.length+1)) (F G : Fam) : MuestraTabla (A v F G) := by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · rw [Af]
      exact (pb_A_muestra (h e (by simp)) (hs e (by simp)) F G).por (hm.lee G)
    · rw [Ae]
      have k : u.get i ∈ u ++ [e] := List.mem_append_left _ (List.get_mem u i)
      exact pb_A_muestra (h _ k) (hs _ k) F G
  obtain ⟨τ,hτ⟩ := pb_pasos (c := u.length+1) (m := u.length) (s := Fin.castSucc) (t := Fin.succ) (by omega)
    (Fin.castSucc_injective _) hA fun H => signoAx (H 0).1 * signoAx (H (Fin.last _)).2/2
  refine ⟨τ,fc_plano_congr (fun n hn => ?_) hτ⟩
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let K : pb_Paso n → pb_Paso n → ℝ := fun a b =>
    signoAx a.2.1 * ((1/(n:ℝ)) * pb_W (pb_A e) n b * (m n (ma_Lin n b.2.2 b.1) * signoAx b.2.2))
  have tr : dotProduct (pb_om n) (((u ++ [e]).map fun e : Eslabon => e.matriz n).prod.mulVec
      fun l => m n l * pb_om n l) = ∑ a, ∑ b, (u.map fun e => pb_N e n).prod a b * K a b := by
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,pb_matriz (hs e (by simp)) n,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,pb_pasa hu n,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have h1 (a : pb_Paso n) : Matrix.vecMul (pb_om n) (pb_U n) a = signoAx a.2.1 := by
      rw [Matrix.vecMul,dotProduct,← show _ = signoAx a.2.1 from pb_unaLinea a.2.1 a.1 (pb_om n)]
      exact sum_congr rfl fun l _ => mul_comm _ _
    have h2 (b : pb_Paso n) : (pb_D e n).mulVec ((pb_V n).mulVec fun l => m n l * pb_om n l) b =
        (1/(n:ℝ)) * pb_W (pb_A e) n b * (m n (ma_Lin n b.2.2 b.1) * signoAx b.2.2) := by
      rw [pb_D,Matrix.mulVec_diagonal]
      congr 1
      exact pb_unaLinea b.2.2 b.1 fun l => m n l * pb_om n l
    refine sum_congr rfl fun a _ => ?_
    rw [h1,Matrix.mulVec,dotProduct,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [h2]
    simp only [K]
    ring
  rw [pb_S,tr,pb_desarrolla u n K,show 2*(u.length+1) - u.length = u.length+1+1 by omega,pow_succ,pow_succ]
  simp only [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Ae,Af]
  have k : pb_W B n (q (Fin.last _)) = pb_W (pb_A e) n (q (Fin.last _)) *
      m n (ma_Lin n (q (Fin.last _)).2.2 (q (Fin.last _)).1) := by
    unfold pb_W
    split_ifs
    · rw [zero_mul]
    · rfl
  rw [k]
  simp only [K]
  field_simp
  ring

/-! ## 3. La palabra vacía: una media en casillas -/

/-- La media en las casillas de una tabla muestreada. -/
theorem pb_media {T : ∀ n, Fin n → Fin n → ℝ} (h : MuestraTabla T) :
    ∃ t, Plano (fun n => (1/(n:ℝ))^2 * ∑ c : Fin n × Fin n, T n c.1 c.2) t := by
  obtain ⟨τ,hτ⟩ := pb_cadena (c := 1) (m := 0) (s := Fin.elim0) (t := Fin.elim0) (F := fun _ => .R)
    (G := fun _ => .C) one_pos (fun a => a.elim0) (fun _ => by simp) (fun j => j.elim0) (P := fun _ => T)
    fun _ => h
  refine ⟨τ,fc_plano_congr (fun n _ => ?_) hτ⟩
  simp only [univ_eq_empty,prod_empty,mul_one,Fin.prod_univ_one,mul_zero,Fin.isValue]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n × Fin n)) _ _ fun q => rfl

/-- Una fila o una columna tiene n casillas. -/
theorem pb_casillas {n : ℕ} {F : Fam} (hF : F = .R ∨ F = .C) (l : LinFis n) :
    ∑ c : Fin n × Fin n, delta l.val (lineaC n F c) = if l.val.1 = F then (n:ℝ) else 0 := by
  obtain ⟨⟨G,v⟩,hl⟩ := l
  by_cases k : G = F
  · subst k
    rw [if_pos rfl]
    have hv := enTodas.mp hl
    have hv' : 0 ≤ v ∧ v < n := by rcases hF with rfl | rfl <;> simpa [lineasFis] using hv
    obtain ⟨i,rfl⟩ : ∃ i : Fin n, v = ((i:ℕ):ℤ) := ⟨⟨v.toNat,by omega⟩,by simp [hv'.1]⟩
    simp only [fc_delta_linea]
    rw [Fintype.sum_prod_type]
    rcases hF with rfl | rfl
    · simp only [idx,Nat.cast_inj,Fin.val_inj,sum_ite_irrel,sum_const,card_univ,Fintype.card_fin,smul_zero,
        nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,if_true]
    · simp only [idx,Nat.cast_inj,Fin.val_inj,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one]
  · rw [if_neg k]
    exact sum_eq_zero fun c _ => if_neg fun j => k (congrArg Prod.fst j)

/-- La palabra abierta vacía es la media de m en las filas y las columnas, leída en las casillas. -/
theorem pb_vacia {m : ∀ n, LinFis n → ℝ} (hm : MuestraLinea m) : ∃ t, Plano (pb_S [] m) t := by
  obtain ⟨τ,hτ⟩ := pb_media (((hm.lee .R).mas (hm.lee .C)).escala (1/2))
  refine ⟨τ,fc_plano_congr (fun n hn => ?_) hτ⟩
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have k {F : Fam} (hF : F = .R ∨ F = .C) : ∑ c : Fin n × Fin n, m n (ma_Lin n F c) =
      n * ∑ l : LinFis n, if l.val.1 = F then m n l else 0 := by
    simp only [← pb_unaLinea F _ (m n)]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_mul,pb_casillas hF l]
    split_ifs <;> ring
  have e : ∑ c : Fin n × Fin n, 1/2 * (m n (ma_Lin n .R (c.1,c.2)) + m n (ma_Lin n .C (c.1,c.2))) =
      n/2 * ∑ l : LinFis n, pb_om n l * (m n l * pb_om n l) := by
    rw [← mul_sum,sum_add_distrib]
    change 1/2 * (∑ c : Fin n × Fin n, m n (ma_Lin n .R c) + ∑ c : Fin n × Fin n, m n (ma_Lin n .C c)) = _
    rw [k (.inl rfl),k (.inr rfl),← mul_add,← sum_add_distrib,← mul_assoc,one_div_mul_eq_div]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    unfold pb_om
    cases l.val.1 <;> simp [signoAx]
  rw [e,pb_S,List.map_nil,List.prod_nil,Matrix.one_mulVec,dotProduct]
  field_simp
  ring

/-! ## 4. El corte por un proyector -/

/-- El proyector aplicado a un vector. -/
theorem pb_eje {e : Eslabon} (he : e.tabla = none) {n : ℕ} (z : LinFis n → ℝ) :
    (e.matriz n).mulVec z = (1/(2*(n:ℝ)) * dotProduct (pb_om n) z) • fun l => e.m n l * pb_om n l := by
  obtain ⟨m,t⟩ := e
  subst he
  ext l
  simp only [Eslabon.matriz,Matrix.mulVec,dotProduct,Matrix.diagonal_mul,matE,Matrix.of_apply,proyFis,pb_om,
    Pi.smul_apply,smul_eq_mul]
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- El valor de una palabra abierta con un proyector es el producto de los de sus dos partes. -/
theorem pb_parte {e : Eslabon} (he : e.tabla = none) (u v : List Eslabon) (m : ∀ n, LinFis n → ℝ) (n : ℕ) :
    pb_S (u ++ e :: v) m n = pb_S u e.m n * pb_S v m n := by
  simp only [pb_S]
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,pb_eje he,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  ring

/-- La traza de una palabra con un proyector es el valor de la palabra abierta que queda al cortarla por él. -/
theorem pb_abre {e : Eslabon} (he : e.tabla = none) (u v : List Eslabon) (n : ℕ) :
    Matrix.trace ((u ++ e :: v).map fun e => e.matriz n).prod = pb_S (v ++ u) e.m n := by
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,Matrix.trace_mul_comm,Matrix.mul_assoc,
    Matrix.trace_mul_comm,← List.prod_append,← List.map_append,pb_S]
  generalize ((v ++ u).map fun e => e.matriz n).prod = M
  obtain ⟨m,t⟩ := e
  subst he
  rw [Matrix.trace,dotProduct,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Eslabon.matriz,Matrix.diagonal_mul,matE,Matrix.of_apply,proyFis,pb_om]
  ring

/-! ## 5. La ley -/

/-- El valor de cualquier palabra abierta tiene límite con error o(1/n). -/
theorem pb_escalar (k : ℕ) : ∀ w : List Eslabon, w.length ≤ k → (∀ e ∈ w, EslabonMuestra e) →
    ∀ m : ∀ n, LinFis n → ℝ, MuestraLinea m → ∃ t, Plano (pb_S w m) t := by
  induction k with
  | zero =>
    intro w hw _ m hm
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
    exact pb_vacia hm
  | succ k ih =>
    intro w hw h m hm
    by_cases hs : ∀ e ∈ w, e.tabla ≠ none
    · by_cases h0 : w = []
      · rw [h0]
        exact pb_vacia hm
      · exact pb_abierta h0 h hs hm
    · push_neg at hs
      obtain ⟨e,he,ht⟩ := hs
      obtain ⟨u,v,rfl⟩ := List.append_of_mem he
      rw [List.length_append,List.length_cons] at hw
      obtain ⟨a,ha⟩ := ih u (by omega) (fun e' k => h e' (List.mem_append_left _ k)) e.m (h e he).1
      obtain ⟨b,hb⟩ := ih v (by omega)
        (fun e' k => h e' (List.mem_append_right _ (List.mem_cons_of_mem _ k))) m hm
      exact ⟨a*b,fc_plano_congr (fun n _ => (pb_parte ht u v m n).symm) (fc_plano_mul ha hb)⟩

/-- Las trazas de palabras no vacías de eslabones muestreados, sin inversas, tienen límite con error o(1/n). -/
theorem leyPalabrasMuestra : LeyPalabrasMuestra := by
  intro L hL h
  by_cases hs : ∀ e ∈ L, e.tabla ≠ none
  · exact pb_cerrada hL h hs
  · push_neg at hs
    obtain ⟨e,he,ht⟩ := hs
    obtain ⟨u,v,rfl⟩ := List.append_of_mem he
    obtain ⟨t,k⟩ := pb_escalar _ (v ++ u) le_rfl (fun e' k => h e' ((List.mem_append.mp k).elim
      (fun k => List.mem_append_right _ (List.mem_cons_of_mem _ k)) fun k => List.mem_append_left _ k)) e.m
        (h e he).1
    exact ⟨t,fc_plano_congr (fun n _ => (pb_abre ht u v n).symm) k⟩

end
end ReinasTercero
#print axioms ReinasTercero.leyPalabrasMuestra
