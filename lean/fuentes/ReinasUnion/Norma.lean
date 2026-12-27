import ReinasRealiza
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Álgebra en el cubo de casillas. El logaritmo se controla con una
única derivada firmada, también si hay caras de peso muy distinto. -/
namespace ReinasUnion.Norma
open Finset ReinasInserta
open ReinasRealiza.Sitios (mixto domina submul)
open ReinasNexos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {s : ℕ} {κ ι : Type} (A : Finset κ) (r : κ → Fin s) (d : ℕ)
  (f g : Finset κ → ℝ)

def precio (f : Finset κ → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, mixto r d U * |diferenciaActiva f U|

theorem uno (U : Finset κ) : 1 ≤ mixto r d U :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (domina r d U)

theorem pos (U : Finset κ) : 0 ≤ mixto r d U := zero_le_one.trans (uno r d U)

theorem pago : 0 ≤ precio A r d f :=
  sum_nonneg fun U _ => mul_nonneg (pos r d U) (abs_nonneg _)

theorem evalua {Y : Finset κ} (h : Y ⊆ A) : |f Y| ≤ precio A r d f := by
  calc
    |f Y| = |∑ U ∈ Y.powerset, diferenciaActiva f U| := by rw [invierteActiva]
    _ ≤ ∑ U ∈ Y.powerset, |diferenciaActiva f U| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ U ∈ A.powerset, |diferenciaActiva f U| := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      intro U hu
      exact mem_powerset.mpr ((mem_powerset.mp hu).trans h)
    _ ≤ precio A r d f := sum_le_sum fun U _ =>
      le_mul_of_one_le_left (abs_nonneg _) (uno r d U)

theorem coincide (h : ∀ Y ⊆ A, f Y = g Y) : precio A r d f = precio A r d g := by
  refine sum_congr rfl fun U hu => ?_
  have he : diferenciaActiva f U = diferenciaActiva g U := by
    refine sum_congr rfl fun V hv => ?_
    rw [h V ((mem_powerset.mp hv).trans (mem_powerset.mp hu))]
  rw [he]

theorem triangular (t : ℝ) :
    precio A r d (fun Y => f Y + t * g Y) ≤ precio A r d f + |t| * precio A r d g := by
  unfold precio
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  have he : diferenciaActiva (fun Y => f Y + t*g Y) U =
      diferenciaActiva f U + t*diferenciaActiva g U := by
    simp only [diferenciaActiva,mul_add,sum_add_distrib,mul_sum]
    exact congrArg _ (sum_congr rfl fun V _ => mul_left_comm _ _ _)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pos r d U)).trans_eq ?_
  rw [abs_mul]
  ring

theorem letras (I : Finset ι) (u : ι → Finset κ) (b : ι → ℝ) :
    precio A r d (Palabras.serie I u b) ≤ ∑ i ∈ I, mixto r d (u i) * |b i| := by
  calc
    _ ≤ ∑ U ∈ A.powerset, ∑ i ∈ I, if u i = U then mixto r d (u i) * |b i| else 0 := by
      refine sum_le_sum fun U _ => ?_
      rw [Palabras.letra]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pos r d U)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases h : u i = U <;> simp [h]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      exact mul_nonneg (pos r d _) (abs_nonneg _)

theorem producto : precio A r d (fun Y => f Y * g Y) ≤ precio A r d f * precio A r d g := by
  let I := A.powerset ×ˢ A.powerset
  let u := fun p : Finset κ × Finset κ => p.1 ∪ p.2
  let b := fun p : Finset κ × Finset κ => diferenciaActiva f p.1 * diferenciaActiva g p.2
  have h (Y : Finset κ) (hy : Y ⊆ A) : f Y * g Y = Palabras.serie I u b Y := by
    have ex (a : Finset κ → ℝ) : a Y =
        ∑ U ∈ A.powerset, if U ⊆ Y then diferenciaActiva a U else 0 :=
      (invierteActiva a Y).symm.trans (extiendeActiva hy _)
    rw [ex f,ex g,Palabras.serie]
    dsimp only [I,u,b]
    rw [sum_product,sum_mul]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun V _ => ?_
    by_cases hu : U ⊆ Y <;> by_cases hv : V ⊆ Y <;> simp [union_subset_iff,hu,hv]
  refine (coincide A r d _ _ h).trans_le ((letras A r d I u b).trans ?_)
  unfold precio
  dsimp only [I,u,b]
  rw [sum_product,sum_mul]
  refine sum_le_sum fun U _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun V _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (submul r d U V) (by positivity :
    0 ≤ |diferenciaActiva f U| * |diferenciaActiva g V|)).trans_eq (by ring)

def tramo (f : Finset κ → ℝ) (t : ℝ) (U : Finset κ) := Real.log (1+t*f U)
def pendiente (f : Finset κ → ℝ) (t : ℝ) (U : Finset κ) := f U / (1+t*f U)

variable {A r d f}
theorem positiva (h : precio A r d f ≤ 1/2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Y : Finset κ} (hy : Y ⊆ A) : 0 < 1+t*f Y := by
  have hz := (abs_le.mp ((evalua A r d f hy).trans h)).1
  nlinarith only [mul_le_mul_of_nonneg_left hz ht.1,ht.2]

theorem derivada (h : precio A r d f ≤ 1/2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    precio A r d (pendiente f t) ≤ 2*precio A r d f := by
  let v := pendiente f t
  have eq (Y : Finset κ) (hy : Y ⊆ A) : v Y = f Y + (-t) * (f Y * v Y) := by
    have hp := (positiva h ht hy).ne'
    dsimp [v,pendiente]
    field_simp
    ring
  have he := (coincide A r d v _ eq).trans_le
    (triangular A r d f (fun Y => f Y * v Y) (-t))
  rw [abs_neg,abs_of_nonneg ht.1] at he
  have hp := mul_le_mul ht.2 (producto A r d f v) (pago _ _ _ _) zero_le_one
  have hq := mul_le_mul_of_nonneg_right h (pago A r d v)
  change precio A r d v ≤ _
  linarith only [he,hp,hq]

variable (A r d)
def lectura (a : Finset κ → ℝ) (g : Finset κ → ℝ) :=
  ∑ U ∈ A.powerset, mixto r d U * (a U * diferenciaActiva g U)

def signo (g : Finset κ → ℝ) (U : Finset κ) := if 0 ≤ diferenciaActiva g U then (1:ℝ) else -1

theorem alcanza (f : Finset κ → ℝ) : lectura A r d (signo f) f = precio A r d f := by
  refine sum_congr rfl fun U _ => ?_
  unfold signo
  split
  · rename_i hp
    rw [abs_of_nonneg hp,one_mul]
  rename_i hp
  rw [abs_of_neg (lt_of_not_ge hp),neg_one_mul]

theorem dominaLectura (f g : Finset κ → ℝ) : lectura A r d (signo f) g ≤ precio A r d g := by
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (pos r d U)
  unfold signo
  split
  · rw [one_mul]; exact le_abs_self _
  rw [neg_one_mul]; exact neg_le_abs _

variable {A r d}
theorem derivaLectura (h : precio A r d f ≤ 1/2) (a : Finset κ → ℝ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun z => lectura A r d a (tramo f z)) (lectura A r d a (pendiente f t)) t := by
  have hd (Y : Finset κ) (hy : Y ⊆ A) :
      HasDerivAt (fun z => tramo f z Y) (pendiente f t Y) t := by
    have hl := (((hasDerivAt_id' t).mul_const (f Y)).const_add 1).log (positiva h ht hy).ne'
    simpa only [one_mul,tramo,pendiente] using hl
  have du (U : Finset κ) (hu : U ∈ A.powerset) :
      HasDerivAt (fun z => diferenciaActiva (tramo f z) U) (diferenciaActiva (pendiente f t) U) t := by
    exact HasDerivAt.sum (u:=U.powerset)
      (A:=fun Y z => (-1:ℝ)^(U.card-Y.card) * tramo f z Y)
      (A':=fun Y => (-1:ℝ)^(U.card-Y.card) * pendiente f t Y)
      (fun Y hy => (hd Y ((mem_powerset.mp hy).trans (mem_powerset.mp hu))).const_mul _)
  exact HasDerivAt.sum (u:=A.powerset)
    (A:=fun U z => mixto r d U * (a U * diferenciaActiva (tramo f z) U))
    (A':=fun U => mixto r d U * (a U * diferenciaActiva (pendiente f t) U))
    (fun U hu => ((du U hu).const_mul _).const_mul _)

/-- Se eligen los signos una sola vez en t=1, antes de tomar la derivada.
El punto intermedio es común a toda la suma. -/
theorem logaritmo (h : precio A r d f ≤ 1/2) :
    precio A r d (fun Y => Real.log (1 + f Y)) ≤ 2*precio A r d f := by
  let a := signo (tramo f 1)
  have hd := derivaLectura h a
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun z => lectura A r d a (tramo f z)) (fun z => lectura A r d a (pendiente f z))
    zero_lt_one (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  have hz : lectura A r d a (tramo f 0) = 0 := by
    simp [lectura,tramo,diferenciaActiva]
  unfold a at he hz
  rw [hz,sub_zero,sub_zero,div_one,alcanza] at he
  have hb := (dominaLectura A r d (tramo f 1) (pendiente f t)).trans
    (derivada h (Set.Ioo_subset_Icc_self ht))
  rw [he] at hb
  have heq : tramo f 1 = fun Y => Real.log (1 + f Y) := by funext Y; simp [tramo]
  rw [heq] at hb
  exact hb

variable (A r d)
theorem corta (f : Finset κ → ℝ) :
    |ReinasRealiza.Puente.extremo A f d| ≤ precio A r d f := by
  unfold ReinasRealiza.Puente.extremo
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U _ => ?_)
  split
  · exact le_mul_of_one_le_left (abs_nonneg _) (uno r d _)
  rw [abs_zero]
  exact mul_nonneg (pos _ _ _) (abs_nonneg _)

theorem resto (f : Finset κ → ℝ) :
    2^d * |f A - ReinasRealiza.Puente.extremo A f d| ≤ precio A r d f := by
  conv_lhs => rhs; arg 1; lhs; rw [← invierteActiva f A]
  rw [ReinasRealiza.Puente.extremo,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U _ => ?_
  split
  · rw [sub_self,abs_zero,mul_zero]
    exact mul_nonneg (pos _ _ _) (abs_nonneg _)
  rename_i h
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge h)).trans (domina r d U))
    (abs_nonneg _)

variable {A r d}
theorem factoriza (Z p : Finset κ → ℝ)
    (he : ∀ Y ⊆ A, Z Y = Real.exp (p Y)*(1 + f Y)) (h : precio A r d f ≤ 1/2) :
    (∀ Y ⊆ A, 0 < Z Y) ∧
    (∀ Y ⊆ A, Real.log (Z Y) = p Y + Real.log (1+f Y)) ∧
    precio A r d (fun Y => Real.log (Z Y)) ≤ precio A r d p + 2*precio A r d f := by
  have hf (Y) (hy : Y ⊆ A) : 0 < 1+f Y := by
    simpa using positiva h (t:=1) ⟨zero_le_one,le_rfl⟩ hy
  have hl (Y) (hy : Y ⊆ A) : Real.log (Z Y) = p Y + Real.log (1+f Y) := by
    rw [he Y hy, Real.log_mul (Real.exp_pos _).ne' (hf Y hy).ne',Real.log_exp]
  refine ⟨fun Y hy => (he Y hy).symm ▸ mul_pos (Real.exp_pos _) (hf Y hy),hl,?_⟩
  let l := fun Y => Real.log (1+f Y)
  have ht := triangular A r d p l 1
  have ex (Y) (hy : Y ⊆ A) : Real.log (Z Y) = p Y + 1*l Y := by
    rw [one_mul]; exact hl Y hy
  rw [abs_one,one_mul] at ht
  exact (coincide A r d _ _ ex).trans_le (ht.trans (add_le_add le_rfl (logaritmo h)))

end
end ReinasUnion.Norma

