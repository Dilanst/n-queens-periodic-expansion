import ReinasMalla.EstacionariasB
import ReinasMalla.EstacionariasC

/-! # Chorros mansos de sumas en líneas, de núcleos y de sus productos -/
namespace ReinasMalla
open Finset Filter Topology ReinasCoste ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasComponentes (atomoCeldaV soporteCeldaV sumaCeldasV)
open ReinasC2Cierre.Celdas (clave)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {V : Type} [Fintype V] {r n : ℕ}

/-! ## Sumas en una línea -/

/-- La casilla de la línea (F, v) que lleva la etiqueta w. Es la columna, salvo en las columnas, donde es la
fila. -/
def es_par (F : Fam) : Cambio Bool (Option Unit) :=
  match F with
  | .R => ⟨fun b => if b then lee1 none else lee1 (some ()),0,0⟩
  | .C => ⟨fun b => if b then lee1 (some ()) else lee1 none,0,0⟩
  | .D => ⟨fun b => if b then lee1 none else lee1 (some ()) + lee1 none,0,0⟩
  | .A => ⟨fun b => if b then lee1 none else lee1 (some ()) - lee1 none,0,0⟩

/-- La etiqueta interior de una casilla. -/
def es_dentro {n : ℕ} (F : Fam) (e : Fin n × Fin n) : ℤ := if F = .C then e.1 else e.2

theorem es_parPunto {n : ℕ} (F : Fam) (v w : ℤ) (e : Fin n × Fin n) :
    ((e.1:ℤ) = (es_par F).forma n (pon w fun _ => v) false ∧
      (e.2:ℤ) = (es_par F).forma n (pon w fun _ => v) true) ↔ w = es_dentro F e ∧ v = idx F e.1 e.2 := by
  cases F <;> simp only [es_par,Cambio.forma,afin,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,Pi.add_apply,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero,idx,pon,es_dentro,
    reduceCtorEq] <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega

/-- Una tabla como suma de deltas de casilla. -/
theorem es_tablaSuma (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (x : Bool → ℤ) :
    tablaZ T n x = ∑ e : Fin n × Fin n, if (e.1:ℤ) = x false ∧ (e.2:ℤ) = x true then T n e.1 e.2 else 0 := by
  unfold tablaZ
  split_ifs with h
  · rw [sum_eq_single ((⟨(x false).toNat,by omega⟩,⟨(x true).toNat,by omega⟩) : Fin n × Fin n)]
    · rw [if_pos ⟨Int.toNat_of_nonneg h.1.1,Int.toNat_of_nonneg h.2.1⟩]
    · intro e _ hne
      refine if_neg fun he => hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [← he.1,Int.toNat_natCast]
      · simp only [← he.2,Int.toNat_natCast]
    · exact fun h => absurd (mem_univ _) h
  · refine (sum_eq_zero fun e _ => if_neg fun he => h ?_).symm
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    omega

theorem es_lineaCaja {n : ℕ} (T : ∀ n, Fin n → Fin n → ℝ) (F : Fam) (v : ℤ) :
    ∑ w ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n), tablaZ T n ((es_par F).forma n (pon w fun _ => v)) =
      es_linea n (T n) F v := by
  simp only [es_tablaSuma,es_parPunto]
  rw [sum_comm,es_linea]
  refine sum_congr rfl fun e _ => ?_
  have hm : es_dentro F e ∈ Icc (-(((1:ℕ):ℤ)*n)) (((1:ℕ):ℤ)*n) := by
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    unfold es_dentro
    rw [mem_Icc]
    split_ifs <;> constructor <;> push_cast <;> omega
  by_cases hv : v = idx F e.1 e.2
  · simp only [hv,and_true,if_true]
    rw [sum_ite_eq' ,if_pos hm]
  · simp only [hv,and_false,if_false,sum_const_zero]

/-- La suma de una tabla con chorros mansos en cada línea. -/
theorem es_Ch.linea (hS : LeySuma) {T : ℝ → ∀ n, Fin n → Fin n → ℝ}
    (h : es_Ch r fun n (x : Bool → ℤ) t => tablaZ (T t) n x) (F : Fam) :
    es_Ch r fun n (x : Unit → ℤ) t => es_linea n (T t n) F (x ()) := by
  refine ((h.afina (es_par F)).caja hS 1).igual fun n _ x t => ?_
  exact (es_lineaCaja (T t) F (x ())).symm

/-! ## Sumas en todas las líneas de una familia -/

theorem es_Ch.lineas (hS : LeySuma) {f : ℕ → (Option V → ℤ) → ℝ → ℝ} (h : es_Ch r f) (F : Fam)
    (h0 : ∀ n x t, x none ∉ lineasFis n F → f n x t = 0) :
    es_Ch r fun n x t => ∑ v ∈ lineasFis n F, f n (pon v x) t := by
  refine (h.caja hS 2).igual fun n hn x t => ?_
  exact sum_subset (fun v hv => cajaLinea hn F hv) fun v _ hv => h0 n _ t hv

/-! ## Núcleos -/

/-- Núcleo con r chorros mansos, familia a familia. -/
def es_NC (r : ℕ) (A : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∀ F F', es_Ch r fun n (x : Bool → ℤ) t => nucleoDe (A n t) (F,x false) (F',x true)

theorem es_nucleoFuera {n : ℕ} (A : Matrix (LinFis n) (LinFis n) ℝ) {l l' : Fam × ℤ}
    (h : l ∉ todasFis n ∨ l' ∉ todasFis n) : nucleoDe A l l' = 0 := by
  unfold nucleoDe
  exact dif_neg fun a => h.elim (fun h => h a.1) fun h => h a.2

/-- El producto de matrices, como suma en las líneas. -/
theorem es_nucleoPor {n : ℕ} (A B : Matrix (LinFis n) (LinFis n) ℝ) (l l' : Fam × ℤ) :
    nucleoDe (A * B) l l' = ∑ F, ∑ v ∈ lineasFis n F, nucleoDe A l (F,v) * nucleoDe B (F,v) l' := by
  rw [← sumaLineas fun m => nucleoDe A l m * nucleoDe B m l']
  by_cases h : l ∈ todasFis n ∧ l' ∈ todasFis n
  · rw [nucleoDe,dif_pos h,Matrix.mul_apply]
    refine sum_congr rfl fun m _ => ?_
    unfold nucleoDe
    rw [dif_pos ⟨h.1,m.2⟩,dif_pos ⟨m.2,h.2⟩]
  · rw [es_nucleoFuera _ (not_and_or.mp h)]
    refine (sum_eq_zero fun m _ => ?_).symm
    rcases not_and_or.mp h with h | h
    · rw [es_nucleoFuera _ (Or.inl h),zero_mul]
    · rw [es_nucleoFuera B (Or.inr h),mul_zero]

variable {A B : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ}

theorem es_NC.por (hS : LeySuma) (hA : es_NC r A) (hB : es_NC r B) : es_NC r fun n t => A n t * B n t := by
  intro F F'
  have hf (G : Fam) : es_Ch r fun n (y : Option Bool → ℤ) t =>
      nucleoDe (A n t) (F,y (some false)) (G,y none) * nucleoDe (B n t) (G,y none) (F',y (some true)) := by
    refine es_Ch.por ?_ ?_
    · exact (hA F G).renombra fun b => if b then none else some false
    · exact (hB G F').renombra fun b => if b then some true else none
  refine (es_Ch.suma univ fun G _ => (hf G).lineas hS G fun n _ t hy => ?_).igual fun n _ x t => ?_
  · rw [es_nucleoFuera (A n t) (Or.inr fun h => hy (enTodas.mp h)),zero_mul]
  · exact es_nucleoPor _ _ _ _

theorem es_NC.menos (hA : es_NC r A) : es_NC r fun n t => -A n t := fun F F' =>
  ((hA F F').escala (-1)).igual fun n _ x t => by
    unfold nucleoDe
    split_ifs <;> simp

/-- Traza de un núcleo. -/
theorem es_NC.traza (hS : LeySuma) (hA : es_NC r A) : es_Ch r fun n (_ : Empty → ℤ) t =>
    ∑ F, ∑ v ∈ lineasFis n F, nucleoDe (A n t) (F,v) (F,v) :=
  es_Ch.suma univ fun F _ => ((hA F F).renombra fun _ => (none : Option Empty)).lineas hS F fun n _ t hy =>
    es_nucleoFuera (A n t) (Or.inl fun h => hy (enTodas.mp h))

/-! ## Cruces y matriz corregida, desde sus tablas -/

theorem es_cruceTabla (hn : 0 < n) (G : ∀ n, Fin n → Fin n → ℝ) {F F' : Fam} {m : ℕ} {s : Cambio Bool Bool}
    (h : cruza F F' = some (m,s)) (x : Bool → ℤ) :
    cruceFis n (G n) (F,x false) (F',x true) = s.lee m (tablaZ G) n x := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := cruceLee (T := fun n i j => (n:ℝ) * G n i j) h hn x
  have h2 : (fun i j => (n:ℝ) * G n i j / n) = G n := by
    funext i j; exact mul_div_cancel_left₀ _ hp
  have h3 (y : Bool → ℤ) : tablaZ (fun n i j => (n:ℝ) * G n i j) n y = n * tablaZ G n y := by
    unfold tablaZ; split_ifs <;> simp
  rw [h2] at h1
  refine mul_left_cancel₀ hp (h1.trans ?_)
  unfold Cambio.lee
  by_cases hd : ∀ w, ((m:ℤ)+1) ∣ s.forma n x w
  · simp only [if_pos hd,h3]
  · simp only [if_neg hd,mul_zero]

theorem es_Ch.cruces {G : ℝ → ∀ n, Fin n → Fin n → ℝ}
    (h : es_Ch r fun n (x : Bool → ℤ) t => tablaZ (G t) n x) (F F' : Fam) :
    es_Ch r fun n (x : Bool → ℤ) t => HFis n (G t n) (F,x false) (F',x true) := by
  have hp : es_Ch r fun n (_ : Bool → ℤ) (_ : ℝ) => signoAx F * signoAx F'/2 * (1/(n:ℝ))^1 :=
    es_Ch.cte ((mansa_h 1).escala _)
  have key : es_Ch r fun n (x : Bool → ℤ) t => cruceFis n (G t n) (F,x false) (F',x true) := by
    cases hc : cruza F F' with
    | none =>
      exact (es_Ch.cte (mansa_cte 0)).igual fun n _ x t => by rw [cruceFis,if_pos (cruzaNada.mp hc)]
    | some p =>
      obtain ⟨m,s⟩ := p
      exact (h.lee s m).igual fun n hn x t => es_cruceTabla hn (G t) hc x
  refine (key.mas hp).igual fun n _ x t => ?_
  simp only [HFis,proyFis]
  ring

/-- La matriz corregida, escrita con su tabla de respuesta G y la de exceso I. -/
theorem es_Ch.matriz (hS : LeySuma) {G I : ℝ → ∀ n, Fin n → Fin n → ℝ}
    (hG : es_Ch r fun n (x : Bool → ℤ) t => tablaZ (G t) n x)
    (hI : es_Ch r fun n (x : Bool → ℤ) t => tablaZ (I t) n x) (F F' : Fam) :
    es_Ch r fun n (x : Bool → ℤ) t => dosLineas F F' n x * (igualZ F F' n x *
      (1 + es_linea n (I t n) F (x false)) + HFis n (G t n) (F,x false) (F',x true)) :=
  (es_Ch.cte (mansaDos F F')).por (((es_Ch.cte (mansaIgual F F')).por ((es_Ch.cte (mansa_cte 1)).mas
    ((hI.linea hS F).renombra fun _ => false))).mas (hG.cruces F F'))

end
end ReinasMalla
