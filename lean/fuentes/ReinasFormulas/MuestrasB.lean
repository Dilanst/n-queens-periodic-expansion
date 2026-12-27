import ReinasFormulas.MuestrasA

/-! # Muestras, parte B: el tablero de lado n dentro del de lado 3n

La casilla (i, j) va a la casilla central (3i + 1, 3j + 1) de su bloque, que tiene el mismo centro, y cada línea
a la que pasa por esas casillas. El margen de V(3n) en la línea hija y el de las casillas centrales en la línea
madre difieren en la media de una segunda diferencia a lo largo de la línea (`mu_segunda`). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. Casillas y líneas hijas -/

/-- La línea v de cada familia va a la línea 3 v más esto. -/
def mu_k : Fam → ℤ
  | .R => 1
  | .C => 1
  | .D => 0
  | .A => 2

/-- La fila o la columna central del bloque. -/
def mu_hijo (i : Fin n) : Fin (3*n) := ⟨3*i+1,by omega⟩

/-- La hija de una línea física es física. -/
theorem mu_dentro {F : Fam} {v : ℤ} (h : v ∈ lineasFis n F) : 3*v + mu_k F ∈ lineasFis (3*n) F := by
  cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo,mu_k] at * <;> omega

/-- La línea que pasa por las casillas centrales de los bloques de otra. -/
def mu_linea (l : LinFis n) : LinFis (3*n) :=
  ⟨(l.val.1,3*l.val.2+mu_k l.val.1),enTodas.mpr (mu_dentro (enTodas.mp l.2))⟩

/-- Una línea y su hija tienen el mismo centro, dividido cada uno por su lado. -/
theorem mu_lineaCentro (l : LinFis n) : centroL (mu_linea l).val/((3*n:ℕ):ℝ) = centroL l.val/n := by
  have e : centroL (mu_linea l).val = 3 * centroL l.val := by
    obtain ⟨⟨F,v⟩,h⟩ := l
    cases F <;> simp only [mu_linea,centroL,mu_k] <;> push_cast <;> ring
  rw [e,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Una casilla y su hija tienen el mismo centro. -/
theorem mu_hijoCentro (i : Fin n) : (((mu_hijo i:ℕ):ℝ)+1/2)/((3*n:ℕ):ℝ) = (((i:ℕ):ℝ)+1/2)/n := by
  have e : ((mu_hijo i:ℕ):ℝ)+1/2 = 3*(((i:ℕ):ℝ)+1/2) := by simp only [mu_hijo]; push_cast; ring
  rw [e,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num)

/-- La línea F de la casilla hija es la hija de la línea F. -/
theorem mu_lineaCasilla (F : Fam) (i j : Fin n) :
    mu_linea (ma_Lin n F (i,j)) = ma_Lin (3*n) F (mu_hijo i,mu_hijo j) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  cases F <;> simp only [mu_linea,ma_Lin,lineaC,idx,mu_k,mu_hijo] <;> push_cast <;> ring

/-! ## 2. El margen como suma en una etiqueta -/

/-- El margen, como suma en una etiqueta de 0 a n − 1. -/
theorem mu_margen (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (F : Fam) (v : ℤ) :
    ma_Mar n (T n) (F,v) = (1/(n:ℝ)) * ∑ t ∈ range n, tablaZ T n (ma_Casilla F v (t:ℤ)) := by
  rw [ma_unaEtiqueta]
  congr 1
  symm
  refine sum_of_injOn (fun t : ℕ => (t:ℤ)) (fun a _ b _ h => Nat.cast_injective h) (fun t ht => ?_)
    (fun s _ hs => ?_) fun _ _ => rfl
  · have := mem_range.mp (mem_coe.mp ht)
    rw [mem_coe,mem_Icc]
    constructor <;> push_cast <;> omega
  · unfold tablaZ
    rw [dif_neg]
    intro h
    have hs' : 0 ≤ s ∧ s < n := by
      cases F <;> simp only [ma_Casilla,Bool.false_eq_true,if_false,if_true] at h <;> omega
    exact hs ⟨s.toNat,by rw [mem_coe,mem_range]; omega,Int.toNat_of_nonneg hs'.1⟩

/-- La tabla de las casillas centrales, prolongada por cero, es la grande leída en 3 x + 1. -/
theorem mu_tablaHija (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (x : Bool → ℤ) :
    tablaZ (fun m i j => V (3*m) (mu_hijo i) (mu_hijo j)) n x = tablaZ V (3*n) fun b => 3 * x b + 1 := by
  unfold tablaZ
  by_cases h : (0 ≤ x false ∧ x false < n) ∧ 0 ≤ x true ∧ x true < n
  · rw [dif_pos h,dif_pos (by beta_reduce; omega)]
    change V (3*n) (mu_hijo _) (mu_hijo _) = _
    have e (b : Bool) (hb : 0 ≤ x b) : 3 * (x b).toNat + 1 = (3 * x b + 1).toNat := by omega
    congr 1
    · exact Fin.ext (e false h.1.1)
    · exact Fin.ext (e true h.2.1)
  · rw [dif_neg h,dif_neg (by beta_reduce; omega)]

/-- Una suma de 3n términos, de tres en tres. -/
theorem mu_tres (g : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ range (3*n), g s = ∑ t ∈ range n, (g (3*t) + g (3*t+1) + g (3*t+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by ring,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

/-- Un paso a lo largo de la línea. -/
def mu_e : Fam → Bool → ℤ
  | .R, b => if b then 1 else 0
  | .C, b => if b then 0 else 1
  | .D, _ => 1
  | .A, b => if b then 1 else -1

/-- La casilla central del bloque t de la línea hija de (F, v), menos (1, 1). -/
def mu_x (F : Fam) (v : ℤ) (t : ℕ) (b : Bool) : ℤ := 3 * ma_Casilla F v t b

theorem mu_centroFila (F : Fam) (v : ℤ) (t : ℕ) :
    ma_Casilla F (3*v+mu_k F) (3*(t:ℤ)+1) = fun b => mu_x F v t b + 1 := by
  funext b
  cases F <;> cases b <;> simp only [ma_Casilla,mu_k,mu_x,Bool.false_eq_true,if_false,if_true] <;> ring

theorem mu_antesFila (F : Fam) (v : ℤ) (t : ℕ) :
    ma_Casilla F (3*v+mu_k F) (3*(t:ℤ)) = fun b => mu_x F v t b + (1 - mu_e F b) := by
  funext b
  cases F <;> cases b <;> simp only [ma_Casilla,mu_k,mu_x,mu_e,Bool.false_eq_true,if_false,if_true] <;> ring

theorem mu_trasFila (F : Fam) (v : ℤ) (t : ℕ) :
    ma_Casilla F (3*v+mu_k F) (3*(t:ℤ)+2) = fun b => mu_x F v t b + (1 + mu_e F b) := by
  funext b
  cases F <;> cases b <;> simp only [ma_Casilla,mu_k,mu_x,mu_e,Bool.false_eq_true,if_false,if_true] <;> ring

/-- La segunda diferencia de una función de casillas en el bloque de x, en la dirección de la línea. -/
def mu_dos (F : Fam) (f : (Bool → ℤ) → ℝ) (x : Bool → ℤ) : ℝ :=
  f (fun b => x b + (1 - mu_e F b)) + f (fun b => x b + (1 + mu_e F b)) - 2 * f fun b => x b + 1

/-- Margen hijo menos margen de las casillas centrales. -/
theorem mu_segunda (V : ∀ n, Fin n → Fin n → ℝ) (l : LinFis n) :
    ma_Mar (3*n) (V (3*n)) (mu_linea l).val - ma_Mar n (fun i j => V (3*n) (mu_hijo i) (mu_hijo j)) l.val =
      (1/(3*(n:ℝ))) * ∑ t ∈ range n, mu_dos l.val.1 (tablaZ V (3*n)) (mu_x l.val.1 l.val.2 t) := by
  obtain ⟨⟨F,v⟩,h⟩ := l
  have e1 : ma_Mar (3*n) (V (3*n)) (F,3*v+mu_k F) = _ := mu_margen V (3*n) F (3*v+mu_k F)
  have e2 : ma_Mar n (fun i j => V (3*n) (mu_hijo i) (mu_hijo j)) (F,v) = _ :=
    mu_margen (fun m i j => V (3*m) (mu_hijo i) (mu_hijo j)) n F v
  change ma_Mar (3*n) (V (3*n)) (F,3*v+mu_k F) - ma_Mar n _ (F,v) = _
  rw [e1,e2,mu_tres,Nat.cast_mul,Nat.cast_ofNat]
  simp only [mu_tablaHija]
  have e3 (t : ℕ) : (fun b => 3 * ma_Casilla F v (t:ℤ) b + 1) = fun b => mu_x F v t b + 1 := rfl
  have e4 : 1/(n:ℝ) = 1/(3*(n:ℝ)) * 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    · have : (n:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
  rw [e4,mul_assoc,← mul_sub,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  push_cast
  rw [mu_centroFila,mu_antesFila,mu_trasFila,e3]
  unfold mu_dos
  ring

end
end ReinasTercero
