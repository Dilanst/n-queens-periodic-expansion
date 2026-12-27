import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Parejas de la forma cuadrática. Cada ocurrencia tiene su propio peso,
incluso cuando coincide con la etiqueta de un par añadido. -/
namespace ReinasContraccion.Pares
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inserta (V : Multiset ι → ℂ) (u : Multiset ι) : ℂ :=
  ∑ t, V (t ::ₘ t ::ₘ u)

def deriva (A : ι → ι → ℂ) (i : ι) (V : Multiset ι → ℂ) (u : Multiset ι) : ℂ :=
  (u.map fun t => A i t * V (u.erase t)).sum

def sustituye (A : ι → ι → ℂ) (i : ι) (V : Multiset ι → ℂ) (u : Multiset ι) : ℂ :=
  ∑ t, A i t * V (t ::ₘ u)

def suma (W : ℕ → Multiset ι → ℂ) (j : ℕ) : ℕ → Multiset ι → ℂ
  | 0 => W j
  | l+1 => inserta (suma W j l)

def c (l : ℕ) : ℂ := (-1/2:ℂ)^l / (l.factorial : ℂ)

def V (W : ℕ → Multiset ι → ℂ) (j p : ℕ) (u : Multiset ι) : ℂ :=
  c (j-p) * suma W j (j-p) u

section Cuenta
variable (A : ι → ι → ℂ) (i : ι) (D : Multiset ι → ℂ) (u : Multiset ι)

omit [DecidableEq ι] in
theorem intercambia (g : ι → ι → ℂ) :
    ∑ a, (u.map fun t => g a t).sum = (u.map fun t => ∑ a, g a t).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons t v ih => simp only [Multiset.map_cons,Multiset.sum_cons,sum_add_distrib,ih]

omit [Fintype ι] [DecidableEq ι] in
theorem producto (b : ℂ) (g : ι → ℂ) :
    b * (u.map g).sum = (u.map fun t => b * g t).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons t v ih => simp only [Multiset.map_cons,Multiset.sum_cons,mul_add,ih]

theorem parDeriva :
    inserta (deriva A i D) u = deriva A i (inserta D) u + 2 * sustituye A i D u := by
  have h (a : ι) :
      deriva A i D (a ::ₘ a ::ₘ u) =
      (u.map fun t => A i t * D (a ::ₘ a ::ₘ u.erase t)).sum + 2 * (A i a * D (a ::ₘ u)) := by
    simp only [deriva,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head]
    have he : (u.map fun t => A i t * D ((a ::ₘ a ::ₘ u).erase t)) =
        (u.map fun t => A i t * D (a ::ₘ a ::ₘ u.erase t)) := by
      apply Multiset.map_congr rfl
      intro t ht
      rw [Multiset.erase_cons_tail_of_mem (Multiset.mem_cons_of_mem ht),
        Multiset.erase_cons_tail_of_mem ht]
    rw [he]
    ring
  unfold inserta
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,intercambia]
  simp only [deriva,sustituye,mul_sum]

omit [DecidableEq ι] in
theorem parSustituye :
    inserta (sustituye A i D) u = sustituye A i (inserta D) u := by
  unfold inserta sustituye
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Multiset.cons_swap t a, Multiset.cons_swap t a]

theorem escalaD (b : ℂ) :
    deriva A i (fun v => b * D v) u = b * deriva A i D u := by
  unfold deriva
  rw [producto]
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq ι] in
theorem escalaS (b : ℂ) :
    sustituye A i (fun v => b * D v) u = b * sustituye A i D u := by
  unfold sustituye
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Cuenta

theorem factorial (l : ℕ) : c (l+1) * (2 * ((l:ℂ)+1)) = -c l := by
  have hl : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hm : (l:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  unfold c
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

section Paso
variable (W : ℕ → Multiset ι → ℂ) (A : ι → ι → ℂ)
  (hW : ∀ j i u, W (j+1) (i ::ₘ u) = deriva A i (W j) u)
  (h0 : ∀ j (u : Multiset ι), u.card ≠ 2*j → W j u = 0)

include hW in
theorem abre (j : ℕ) (i : ι) (l : ℕ) (u : Multiset ι) :
    suma W (j+1) (l+1) (i ::ₘ u) =
    deriva A i (suma W j (l+1)) u + 2 * ((l:ℂ)+1) * sustituye A i (suma W j l) u := by
  induction l generalizing u with
  | zero =>
    simp only [suma, Nat.cast_zero, zero_add, mul_one]
    rw [← parDeriva]
    unfold inserta
    refine sum_congr rfl fun a _ => ?_
    rw [Multiset.cons_swap a i, Multiset.cons_swap a i, hW]
  | succ l ih =>
    have he :
        suma W (j+1) (l+1+1) (i ::ₘ u) =
        inserta (deriva A i (suma W j (l+1))) u +
        2 * ((l:ℂ)+1) * inserta (sustituye A i (suma W j l)) u := by
      rw [suma]
      unfold inserta
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [Multiset.cons_swap a i, Multiset.cons_swap a i, ih]
    rw [he,parDeriva,parSustituye,Nat.cast_succ]
    simp only [suma]
    ring

omit [DecidableEq ι] in
include h0 in
theorem grado (j l : ℕ) (u : Multiset ι) (h : u.card + 2*l ≠ 2*j) :
    suma W j l u = 0 := by
  induction l generalizing u with
  | zero => exact h0 _ _ (by omega)
  | succ l ih =>
    rw [suma,inserta]
    apply sum_eq_zero
    intro t _
    apply ih
    simp only [Multiset.card_cons]
    omega

include hW h0 in
theorem paso (j p : ℕ) (i : ι) (u : Multiset ι) (hu : u.card = 2*p+1) :
    V W (j+1) (p+1) (i ::ₘ u) =
    deriva A i (V W j p) u - sustituye A i (V W j (p+1)) u := by
  by_cases h : j ≤ p
  · have hz : sustituye A i (V W j (p+1)) u = 0 := by
      unfold sustituye
      apply sum_eq_zero
      intro t _
      have ha : (t ::ₘ u).card ≠ 2*j := by rw [Multiset.card_cons]; omega
      simp [V,Nat.sub_eq_zero_of_le (by omega : j ≤ p+1),suma,h0 _ _ ha]
    rw [hz,sub_zero]
    unfold V
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_eq_zero_of_le h,suma]
    rw [hW,escalaD]
  · let l := j - (p+1)
    have hs : j-p = l+1 := by dsimp [l]; omega
    unfold V
    rw [Nat.succ_sub_succ_eq_sub,hs,abre W A hW,escalaD,escalaS,mul_add,← mul_assoc (c (l+1)) (2 * _),factorial]
    change _ + -c l * _ = _ - c l * _
    ring

omit [DecidableEq ι] in
theorem vacio (j : ℕ) :
    ((j+1:ℕ):ℂ) * V W (j+1) 0 0 =
    -(1/2:ℂ) * ∑ t, V W (j+1) 1 (t ::ₘ t ::ₘ 0) := by
  have hc : ((j+1:ℕ):ℂ) * c (j+1) = -(1/2:ℂ) * c j := by
    rw [Nat.cast_succ]
    calc
      _ = (1/2:ℂ) * (c (j+1) * (2 * ((j:ℂ)+1))) := by ring
      _ = _ := by rw [factorial]; ring
  unfold V
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  rw [← mul_assoc,hc,suma,inserta,← mul_sum, mul_assoc]

end Paso
end
end ReinasContraccion.Pares

