import ReinasSaldo.Libre

/-! Conversión de la suma sobre juegos a contactos simultáneos.
La restricción opera sobre líneas, antes de tomar derivadas. -/
namespace ReinasSaldo.Contactos
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasFibras.Insercion
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (z : ℂ)

theorem alterna (A : Finset ℕ) :
    ∑ I ∈ A.powerset, (-1:ℂ)^I.card = if A = ∅ then 1 else 0 := by
  have h := (prod_one_add (f:=fun _ : ℕ => (-1:ℂ)) A).symm
  simp only [prod_const] at h
  rw [h]
  by_cases he : A = ∅
  · simp [he]
  simp [he,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)]

theorem solo (A : Finset ℕ) (k : ℕ) :
    (∑ I ∈ A.powerset, if I.card = k then (1:ℂ) else 0) = A.card.choose k := by
  rw [← sum_filter, ← powersetCard_eq_filter, sum_const,card_powersetCard,nsmul_eq_mul,mul_one]

def signo (F : Finset ℕ) : ℂ := if 2 ≤ F.card then (-1:ℂ)^F.card else 0

theorem cuenta (A : Finset ℕ) :
    ∑ F ∈ A.powerset, signo F = ((A.card - 1:ℕ):ℂ) := by
  have eq (F : Finset ℕ) :
      signo F = (-1:ℂ)^F.card - (if F.card = 0 then 1 else 0) +
        (if F.card = 1 then 1 else 0) := by
    by_cases h : 2 ≤ F.card
    · simp [signo,h,show F.card ≠ 0 by omega,show F.card ≠ 1 by omega]
    rcases (show F.card = 0 ∨ F.card = 1 by omega) with hh|hh <;> norm_num [signo,hh]
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,alterna,solo,solo,Nat.choose_zero_right,Nat.choose_one_right]
  by_cases he : A = ∅
  · simp [he]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  rw [if_neg he,Nat.cast_sub (by omega),Nat.cast_one]
  ring

def libre (I : Finset ℕ) :=
  ∑ T ∈ juegos U L, if Disjoint I (Libre.ocupadas T) then cambio x T z else 0

def mixta (F : Finset ℕ) := ∑ I ∈ F.powerset, (-1:ℂ)^I.card * libre U L x z I

theorem seleccion (F A : Finset ℕ) :
    (∑ I ∈ F.powerset, if Disjoint I A then (-1:ℂ)^I.card else 0) =
      if F ⊆ A then 1 else 0 := by
  have eq : F.powerset.filter (fun I => Disjoint I A) = (F \ A).powerset := by
    ext I
    simp only [mem_filter,mem_powerset,Finset.disjoint_left,Finset.subset_iff,mem_sdiff]
    exact ⟨fun h _ hi => ⟨h.1 hi,h.2 hi⟩,fun h =>
      ⟨fun _ hi => (h hi).1,fun _ hi => (h hi).2⟩⟩
  rw [← sum_filter,eq,alterna]
  simp only [sdiff_eq_empty_iff_subset]

theorem conjunta (F : Finset ℕ) :
    mixta U L x z F =
    ∑ T ∈ juegos U L, if F ⊆ Libre.ocupadas T then cambio x T z else 0 := by
  simp only [mixta,libre,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [mul_ite,mul_zero]
  conv_lhs =>
    arg 2; ext I; rw [← ite_zero_mul]
  rw [← sum_mul,seleccion,ite_mul,one_mul,zero_mul]

theorem incidencia (e A : Finset ℕ) :
    (∑ F ∈ e.powerset, if F ⊆ A then signo F else 0) = (((A ∩ e).card-1:ℕ):ℂ) := by
  have eq : e.powerset.filter (fun F => F ⊆ A) = (A ∩ e).powerset := by
    ext F
    simp only [mem_filter,mem_powerset,Finset.subset_iff,mem_inter]
    exact ⟨fun h _ hi => ⟨h.2 hi,h.1 hi⟩,fun h =>
      ⟨fun _ hi => (h hi).2,fun _ hi => (h hi).1⟩⟩
  rw [← sum_filter,eq,cuenta]

/-- La suma pasa de juegos compatibles de cualquier tamaño a los subconjuntos
de un solo átomo. La dependencia de los demás átomos permanece en mixta. -/
theorem numerador :
    Libre.numerador U L x z =
    ∑ e ∈ fibrasFila U L, (∑ F ∈ e.powerset, signo F * mixta U L x z F) * dx x z e := by
  simp only [Libre.numerador,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [conjunta,mul_sum]
  rw [sum_comm (s:=e.powerset),sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [← incidencia]
  simp only [mul_ite,mul_zero]
  rw [show (∑ F ∈ e.powerset, if F ⊆ Libre.ocupadas T then signo F * cambio x T z else 0) =
    (∑ F ∈ e.powerset, if F ⊆ Libre.ocupadas T then signo F else 0) * cambio x T z
    by simp only [sum_mul,ite_mul,zero_mul]]
  ring

end
end ReinasSaldo.Contactos
