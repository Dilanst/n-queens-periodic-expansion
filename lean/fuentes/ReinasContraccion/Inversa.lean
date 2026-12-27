import ReinasContraccion.Pares
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Inversión finita del peso de las parejas y eliminación de las patas
lineales antes de desarrollar los vértices por etiquetas. -/
namespace ReinasContraccion.Inversa
open Finset Pares
noncomputable section
set_option maxHeartbeats 1900000
variable {ι : Type} [Fintype ι]

def b (a : ℕ) : ℂ := (1/2:ℂ)^a / (a.factorial:ℂ)

theorem producto (n a : ℕ) (ha : a ≤ n) :
    b a * c (n-a) = ((1/2:ℂ)^a * (-1/2:ℂ)^(n-a) * (n.choose a:ℂ)) / (n.factorial:ℂ) := by
  have hh : (n.factorial : ℂ) = (n.choose a:ℂ) * (a.factorial:ℂ) * ((n-a).factorial:ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial ha).symm
  have hp : (n.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have hi : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hj : ((n-a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-a)
  unfold b c
  rw [hh]
  field_simp
  ring

theorem binomio (n : ℕ) :
    ∑ a ∈ range (n+1), b a * c (n-a) = if n = 0 then 1 else 0 := by
  calc
    _ = ((1/2:ℂ) + (-1/2:ℂ))^n / (n.factorial:ℂ) := by
      rw [add_pow,div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [producto n a (Nat.le_of_lt_succ (mem_range.mp ha)),div_eq_mul_inv]
    _ = _ := by
      rw [show (1/2:ℂ) + (-1/2:ℂ) = 0 by norm_num]
      cases n <;> simp

def potencia (F : Multiset ι → ℂ) : ℕ → Multiset ι → ℂ
  | 0 => F
  | l+1 => inserta (potencia F l)

variable (W : ℕ → Multiset ι → ℂ)
theorem reduce (j p a : ℕ) (ha : p+a ≤ j) (u : Multiset ι) :
    potencia (V W j (p+a)) a u =
      c (j-p-a) * suma W j (j-p) u := by
  induction a generalizing p u with
  | zero => simp [potencia,V]
  | succ a ih =>
    rw [show p + (a+1) = p+1+a by omega,potencia,inserta]
    simp_rw [ih (p+1) (by omega)]
    rw [← mul_sum, show j-p-(a+1) = j-(p+1)-a by omega]
    conv_rhs =>
      arg 2
      rw [show j-p = j-(p+1)+1 by omega,suma,inserta]

def recupera (j p : ℕ) (u : Multiset ι) : ℂ :=
  ∑ a ∈ range (j-p+1), b a * potencia (V W j (p+a)) a u

theorem izquierda (j p : ℕ) (hp : p ≤ j) (u : Multiset ι)
    (hc : u.card = 2*p) (h0 : ∀ a (v : Multiset ι), v.card ≠ 2*a → W a v = 0) :
    recupera W j p u = W j u := by
  calc
    _ = (∑ a ∈ range (j-p+1), b a * c (j-p-a)) * suma W j (j-p) u := by
      rw [recupera,sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [reduce W j p a (by have := mem_range.mp ha; omega),mul_assoc]
    _ = _ := by
      rw [binomio]
      by_cases h : j-p = 0
      · rw [if_pos h,h,suma,one_mul]
      · rw [if_neg h,zero_mul,h0 j u (by omega)]

theorem todo (j p : ℕ) (u : Multiset ι) (hc : u.card = 2*p)
    (h0 : ∀ a (v : Multiset ι), v.card ≠ 2*a → W a v = 0) :
    recupera W j p u = W j u := by
  by_cases hp : p ≤ j
  · exact izquierda W j p hp u hc h0
  have h : j-p = 0 := by omega
  simp [recupera,h,b,potencia,V,c,suma]

def centrada (F : Multiset ι → ℂ) := ∀ u, ∑ i : ι, F (i ::ₘ u) = 0

theorem parCentrado {D : Multiset ι → ℂ} (h : centrada D) :
    centrada (inserta D) := by
  intro u
  unfold inserta
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  refine (sum_congr rfl fun i _ => ?_).trans (h (t ::ₘ t ::ₘ u))
  rw [Multiset.cons_swap i t,Multiset.cons_swap i t]

theorem potenciaCentrada (j : ℕ) (h : centrada (W j)) (a : ℕ) :
    centrada (suma W j a) := by
  induction a with
  | zero => exact h
  | succ a ih => exact parCentrado ih

theorem vestida (j p : ℕ) (h : centrada (W j)) :
    centrada (V W j p) := by
  intro u
  unfold V
  rw [← mul_sum, potenciaCentrada W j h (j-p) u,mul_zero]

theorem cruda [DecidableEq ι] (A : ι → ι → ℂ)
    (ha : ∀ t, ∑ i, A i t = 0)
    (hW : ∀ j i u, W (j+1) (i ::ₘ u) = deriva A i (W j) u)
    (h0 : ∀ j (u : Multiset ι), u.card ≠ 2*j → W j u = 0)
    (j : ℕ) : centrada (W j) := by
  intro u
  cases j with
  | zero =>
    refine sum_eq_zero fun i _ => h0 0 _ ?_
    rw [Multiset.card_cons]; omega
  | succ j =>
    simp_rw [hW,deriva]
    rw [intercambia]
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    rw [← sum_mul,ha,zero_mul]

/-! El exponente auxiliar se lee de la cardinalidad. Esta forma incluye
también monomios impares o de grado por encima del recorte. -/
def H (j : ℕ) (u : Multiset ι) := V W j (u.card / 2) u

def expPar (j : ℕ) (F : Multiset ι → ℂ) (u : Multiset ι) : ℂ :=
  ∑ a ∈ range (j+1), b a * potencia F a u

theorem transporta (j a : ℕ) (u : Multiset ι) :
    potencia (H W j) a u =
    c (j-(u.card / 2 + a)) * suma W j (j-(u.card / 2 + a)+a) u := by
  induction a generalizing u with
  | zero => simp [H,V,potencia]
  | succ a ih =>
    rw [potencia,inserta]
    simp_rw [ih,Multiset.card_cons]
    have hh : (u.card + 1 + 1) / 2 + a = u.card / 2 + (a+1) := by omega
    simp only [hh]
    rw [← mul_sum]
    rfl

theorem deshace (h0 : ∀ a (v : Multiset ι), v.card ≠ 2*a → W a v = 0)
    (j : ℕ) (u : Multiset ι) : expPar j (H W j) u = W j u := by
  by_cases hu : u.card % 2 = 0
  · let p := u.card / 2
    have he : u.card = 2*p := by dsimp [p]; omega
    by_cases hp : p ≤ j
    · rw [← izquierda W j p hp u he h0,expPar,recupera]
      symm
      refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
      · intro a hall
        obtain ⟨ha,hax⟩ := mem_sdiff.mp hall
        have hl : j < p+a := by simp only [mem_range] at ha hax; omega
        rw [transporta,grado W h0 j _ u (by dsimp [p] at hl; omega),mul_zero,mul_zero]
      · intro a ha
        have hl : p+a ≤ j := by simp only [mem_range] at ha; omega
        rw [transporta,reduce W j p a hl]
        change b a * (c (j-p-a) * suma W j (j-p) u) = b a * (c (j-(p+a)) * suma W j (j-(p+a)+a) u)
        rw [show j-(p+a)+a = j-p by omega,show j-(p+a) = j-p-a by omega]
    · rw [h0 j u (by omega),expPar]
      refine sum_eq_zero fun a _ => ?_
      rw [transporta,grado W h0 j _ u (by omega),mul_zero,mul_zero]
  · rw [h0 j u (by omega),expPar]
    refine sum_eq_zero fun a _ => ?_
    rw [transporta,grado W h0 j _ u (by omega),mul_zero,mul_zero]

end
end ReinasContraccion.Inversa

