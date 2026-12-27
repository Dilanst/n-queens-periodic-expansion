import ReinasMalla.Inversa

/-! # La identidad de las masas, para un tamaño y una tabla fijos. Demostrada.

w es la tabla del perfil, v la vacante y ρ la corrección multiplicativa de cada línea. Si los márgenes de
w ∏ (1 + ρ) más v (1 + ρ) son uno y ρ coincide en filas y columnas, entonces
(I + H_w) ρ = −(ψ (1 + ρ) + margen(w q(ρ))), con ψ el defecto de los márgenes de (w, v) y
q(ρ) = ∏ (1 + ρ) − 1 − Σ ρ. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem ma_sumaFam (f : Fam → ℝ) : ∑ F, f F = f .R + f .C + f .D + f .A := by
  rw [show (univ : Finset Fam) = {.R,.C,.D,.A} from rfl]
  simp [add_assoc]

theorem ma_prodFam (f : Fam → ℝ) : ∏ F, f F = f .R * f .C * f .D * f .A := by
  rw [show (univ : Finset Fam) = {.R,.C,.D,.A} from rfl]
  simp [mul_assoc]

theorem ma_pasa (F : Fam) (e : Fin n × Fin n) : lineaC n F e ∈ todasFis n := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  refine enTodas.mpr ?_
  cases F <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega

/-- La línea de familia F de una casilla, entre las líneas físicas. -/
def ma_Lin (n : ℕ) (F : Fam) (e : Fin n × Fin n) : LinFis n := ⟨lineaC n F e,ma_pasa F e⟩

/-- Margen normalizado de una función de casillas en una línea. -/
def ma_Mar (n : ℕ) (c : Fin n → Fin n → ℝ) (l : Fam × ℤ) : ℝ :=
  (1/(n:ℝ)) * ∑ e : Fin n × Fin n, c e.1 e.2 * delta l (lineaC n l.1 e)

/-- Resto cuadrático del producto de las cuatro correcciones de una casilla. -/
def ma_Q (n : ℕ) (u : LinFis n → ℝ) (i j : Fin n) : ℝ :=
  ∏ F, (1 + u (ma_Lin n F (i,j))) - 1 - ∑ F, u (ma_Lin n F (i,j))

theorem ma_mas (c d : Fin n → Fin n → ℝ) (l : Fam × ℤ) :
    ma_Mar n (fun i j => c i j + d i j) l = ma_Mar n c l + ma_Mar n d l := by
  simp only [ma_Mar,add_mul,sum_add_distrib,mul_add]

theorem ma_menos (c d : Fin n → Fin n → ℝ) (l : Fam × ℤ) :
    ma_Mar n (fun i j => c i j - d i j) l = ma_Mar n c l - ma_Mar n d l := by
  simp only [ma_Mar,sub_mul,sum_sub_distrib,mul_sub]

/-- Las líneas que pasan por una casilla son una por familia. -/
theorem ma_porCasilla (e : Fin n × Fin n) (g : LinFis n → ℝ) :
    ∑ l : LinFis n, delta l.val (lineaC n l.val.1 e) * g l = ∑ F, g (ma_Lin n F e) := by
  symm
  refine Fintype.sum_of_injective (fun F => ma_Lin n F e) (fun F F' h => ?_) _ _ (fun l hl => ?_) fun F => ?_
  · exact congrArg (fun l : LinFis n => l.val.1) h
  · unfold delta
    rw [if_neg fun h => hl ⟨l.val.1,Subtype.ext h.symm⟩,zero_mul]
  · change _ = delta (lineaC n F e) (lineaC n F e) * _
    rw [delta,if_pos rfl,one_mul]

/-- ω·u = 0 si u coincide en filas y columnas. -/
theorem ma_omega {u : LinFis n → ℝ} (hu : ∀ v (h : v ∈ lineasFis n .R),
    u ⟨(.R,v),enTodas.mpr h⟩ = u ⟨(.C,v),enTodas.mpr h⟩) : ∑ l : LinFis n, signoAx l.val.1 * u l = 0 := by
  let g (l : Fam × ℤ) : ℝ := if h : l ∈ todasFis n then signoAx l.1 * u ⟨l,h⟩ else 0
  have e (l : LinFis n) : signoAx l.val.1 * u l = g l.val := by simp only [g]; rw [dif_pos l.2]
  simp only [e]
  rw [sumaLineas g,ma_sumaFam]
  have hD : ∑ v ∈ lineasFis n .D, g (.D,v) = 0 := sum_eq_zero fun v _ => by simp [g,signoAx]
  have hA : ∑ v ∈ lineasFis n .A, g (.A,v) = 0 := sum_eq_zero fun v _ => by simp [g,signoAx]
  rw [hD,hA,add_zero,add_zero]
  change ∑ v ∈ lineasFis n .R, g (.R,v) + ∑ v ∈ lineasFis n .R, g (.C,v) = 0
  rw [← sum_add_distrib]
  refine sum_eq_zero fun v hv => ?_
  have h1 : (Fam.R,v) ∈ todasFis n := enTodas.mpr hv
  have h2 : (Fam.C,v) ∈ todasFis n := enTodas.mpr hv
  simp only [g]
  rw [dif_pos h1,dif_pos h2,hu v hv]
  simp only [signoAx]; ring

/-- H_w aplicada a un vector con filas y columnas iguales, por casillas. -/
theorem ma_accion (w : Fin n → Fin n → ℝ) {u : LinFis n → ℝ} (hu : ∀ v (h : v ∈ lineasFis n .R),
    u ⟨(.R,v),enTodas.mpr h⟩ = u ⟨(.C,v),enTodas.mpr h⟩) (l : LinFis n) :
    (matH n fun i j => w i j / n).mulVec u l + ma_Mar n w l.val * u l =
      ma_Mar n (fun i j => w i j * ∑ F, u (ma_Lin n F (i,j))) l.val := by
  have h1 : ∑ l' : LinFis n, proyFis n l.val l'.val * u l' = 0 := by
    have : ∀ l' : LinFis n, proyFis n l.val l'.val * u l' = signoAx l.val.1/(2*n) * (signoAx l'.val.1 * u l') :=
      fun l' => by unfold proyFis; ring
    simp only [this]
    rw [← mul_sum,ma_omega hu,mul_zero]
  have h2 : ∑ l' : LinFis n, cruceFis n (fun i j => w i j / n) l.val l'.val * u l' =
      (1/(n:ℝ)) * ∑ e : Fin n × Fin n, w e.1 e.2 * delta l.val (lineaC n l.val.1 e) *
        ∑ F, if l.val.1 = F then 0 else u (ma_Lin n F e) := by
    have a (l' : LinFis n) : cruceFis n (fun i j => w i j / n) l.val l'.val * u l' =
        ∑ e : Fin n × Fin n, w e.1 e.2 / n * delta l.val (lineaC n l.val.1 e) *
          (delta l'.val (lineaC n l'.val.1 e) * if l.val.1 = l'.val.1 then 0 else u l') := by
      unfold cruceFis
      split_ifs with h
      · simp
      · rw [sum_mul]; exact sum_congr rfl fun e _ => by ring
    simp only [a]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum,ma_porCasilla e fun l' : LinFis n => if l.val.1 = l'.val.1 then 0 else u l']
    change _ * (∑ F, if l.val.1 = F then 0 else u (ma_Lin n F e)) = _
    ring
  have h3 : (matH n fun i j => w i j / n).mulVec u l =
      ∑ l' : LinFis n, cruceFis n (fun i j => w i j / n) l.val l'.val * u l' +
        ∑ l' : LinFis n, proyFis n l.val l'.val * u l' := by
    rw [← sum_add_distrib]
    simp only [← add_mul]
    rfl
  rw [h3,h1,add_zero,h2]
  unfold ma_Mar
  rw [mul_assoc,sum_mul,← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  by_cases h : l.val = lineaC n l.val.1 e
  · have hl : l = ma_Lin n l.val.1 e := Subtype.ext h
    have h4 : ∑ F, u (ma_Lin n F e) = (∑ F, if l.val.1 = F then 0 else u (ma_Lin n F e)) + u l := by
      have : u l = ∑ F, if l.val.1 = F then u (ma_Lin n F e) else 0 := by
        rw [sum_ite_eq,if_pos (mem_univ _),← hl]
      rw [this,← sum_add_distrib]
      exact sum_congr rfl fun F _ => by split_ifs <;> simp
    change _ = w e.1 e.2 * (∑ F, u (ma_Lin n F e)) * _
    rw [h4]; ring
  · unfold delta
    rw [if_neg h]; ring

/-- La identidad algebraica de las masas. -/
theorem ma_identidad (w : Fin n → Fin n → ℝ) (v : LinFis n → ℝ) {u : LinFis n → ℝ}
    (hu : ∀ v (h : v ∈ lineasFis n .R), u ⟨(.R,v),enTodas.mpr h⟩ = u ⟨(.C,v),enTodas.mpr h⟩)
    (hm : ∀ l : LinFis n, ma_Mar n (fun i j => w i j * ∏ F, (1 + u (ma_Lin n F (i,j)))) l.val +
      v l * (1 + u l) = 1) :
    (1 + matH n fun i j => w i j / n).mulVec u = fun l =>
      -((ma_Mar n w l.val + v l - 1) * (1 + u l) + ma_Mar n (fun i j => w i j * ma_Q n u i j) l.val) := by
  funext l
  have h1 := hm l
  have h2 := ma_accion w hu l
  have h3 : ma_Mar n (fun i j => w i j * ma_Q n u i j) l.val =
      ma_Mar n (fun i j => w i j * ∏ F, (1 + u (ma_Lin n F (i,j)))) l.val - ma_Mar n w l.val -
        ma_Mar n (fun i j => w i j * ∑ F, u (ma_Lin n F (i,j))) l.val := by
    rw [← ma_menos,← ma_menos]
    congr 1; funext i j; unfold ma_Q; ring
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,h3]
  linear_combination h1 + h2

/-! ## Una sola etiqueta en cada margen -/

/-- Casilla de la línea (F, v) con etiqueta libre t. -/
def ma_Casilla : Fam → ℤ → ℤ → Bool → ℤ
  | .R, v, t => fun b => if b then t else v
  | .C, v, t => fun b => if b then v else t
  | .D, v, t => fun b => if b then t else v+t
  | .A, v, t => fun b => if b then t else v-t

theorem ma_tablaSuma (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (x : Bool → ℤ) : tablaZ T n x =
    ∑ e : Fin n × Fin n, T n e.1 e.2 * if x false = e.1 ∧ x true = e.2 then 1 else 0 := by
  unfold tablaZ
  split_ifs with h
  · rw [sum_eq_single ((⟨(x false).toNat,by omega⟩,⟨(x true).toNat,by omega⟩) : Fin n × Fin n)]
    · rw [if_pos (by simp only; constructor <;> omega),mul_one]
    · intro e _ he
      rw [if_neg,mul_zero]
      rintro ⟨h1,h2⟩
      refine he (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp only <;> omega
    · exact fun h => absurd (mem_univ _) h
  · symm
    refine sum_eq_zero fun e _ => ?_
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    rw [if_neg,mul_zero]
    rintro ⟨h3,h4⟩
    exact h (by omega)

/-- El margen en una línea cualquiera es una suma normalizada en una etiqueta. -/
theorem ma_unaEtiqueta (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (F : Fam) (v : ℤ) :
    ma_Mar n (T n) (F,v) = (1/(n:ℝ)) *
      ∑ t ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n), tablaZ T n (ma_Casilla F v t) := by
  unfold ma_Mar
  congr 1
  simp only [ma_tablaSuma]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum]
  congr 1
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  have key (s : ℤ) (hs : s ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n))
      (h : ∀ t, (ma_Casilla F v t false = e.1 ∧ ma_Casilla F v t true = e.2) ↔ (t = s ∧ v = idx F e.1 e.2)) :
      delta (F,v) (lineaC n F e) = ∑ t ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n),
        if ma_Casilla F v t false = e.1 ∧ ma_Casilla F v t true = e.2 then (1:ℝ) else 0 := by
    simp only [h]
    rw [sum_eq_single_of_mem s hs fun t _ ht => if_neg fun a => ht a.1]
    unfold delta lineaC
    refine if_congr ?_ rfl rfl
    simp
  cases F
  · exact key e.2 (by rw [mem_Icc]; omega) fun t => by simp only [ma_Casilla,idx]; simp; omega
  · exact key e.1 (by rw [mem_Icc]; omega) fun t => by simp only [ma_Casilla,idx]; simp
  · exact key e.2 (by rw [mem_Icc]; omega) fun t => by simp only [ma_Casilla,idx]; simp; omega
  · exact key e.2 (by rw [mem_Icc]; omega) fun t => by simp only [ma_Casilla,idx]; simp; omega

/-- El margen normalizado de una función acotada por B está acotado por 3 B. -/
theorem ma_cotaMargen (hn : 0 < n) {c : Fin n → Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, |c i j| ≤ B)
    (l : Fam × ℤ) : |ma_Mar n c l| ≤ 3*B := by
  obtain ⟨F,v⟩ := l
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let T (m : ℕ) (i j : Fin m) : ℝ := if e : m = n then c (e ▸ i) (e ▸ j) else 0
  have hT : T n = c := by funext i j; simp [T]
  have hb (x : Bool → ℤ) : |tablaZ T n x| ≤ B := by
    unfold tablaZ
    split_ifs
    · rw [hT]; exact h _ _
    · simpa using hB
  rw [← hT,ma_unaEtiqueta T n F v,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
  have h2 : |∑ t ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n), tablaZ T n (ma_Casilla F v t)| ≤ (3*n)*B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun t _ => hb _).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [Int.card_Icc]
    have : ((((1:ℕ):ℤ)*n + 1 - -(((1:ℕ):ℤ)*n)).toNat : ℝ) = 2*n+1 := by
      have : (((1:ℕ):ℤ)*n + 1 - -(((1:ℕ):ℤ)*n)).toNat = 2*n+1 := by omega
      rw [this]; push_cast; ring
    rw [this]; linarith
  calc _ ≤ 1/(n:ℝ) * ((3*n)*B) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp; ring

end
end ReinasMalla
