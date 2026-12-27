import ReinasCorrespondencia.Factor
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open ReinasRecorte ReinasCorrespondencia

variable {Ω Γ : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (Γ i)]

/-- La inserción distinguida no forma parte de S. Los restantes nombres
    de su componente son S. En Ω 0 se conservan los términos libres. -/
abbrev Separadas (Ω Γ : ℕ → Type) (a : ℕ) :=
  Σ S : Finset (Fin a), Γ S.card × Ω (a-S.card)

def Desmonta (P : ∀ a, Ω a → ℕ → ℂ) (C : ∀ i, Γ i → ℕ → ℂ) (N G : ℕ) : Prop :=
  ∀ a < N, ∃ e : Separadas Ω Γ a ≃ Ω (a+1),
    ∀ (S : Finset (Fin a)) u v, ∀ g ≤ G,
      P (a+1) (e ⟨S,u,v⟩) g = estrella (C S.card u) (P (a-S.card) v) g

theorem porTamano (a : ℕ) (F : ℕ → ℂ) :
    (∑ S : Finset (Fin a), F S.card) = ∑ i ∈ range (a+1), a.choose i * F i := by
  have hu : (univ : Finset (Fin a)).powerset = univ := by ext; simp
  rw [← hu,sum_powerset,card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro i _
  rw [sum_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem precioDistinguido {a i : ℕ} (hi : i ≤ a) :
    (a.choose i:ℂ) * (↑(i+1).factorial * (↑(a-i).factorial:ℂ)) =
      (a.factorial:ℂ)*((i:ℂ)+1) := by
  have e : (a.choose i:ℂ)*i.factorial*(a-i).factorial = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← e]
  ring

/-- Un recuento por objetos etiquetados evita suponer un logaritmo formal.
    La bijección se pide en los objetos completos y conserva los pesos. -/
theorem componenteMarcada {G N : ℕ} {Z F : ℕ → ℕ → ℂ}
    {P : ∀ a, Ω a → ℕ → ℂ} {C : ∀ i, Γ i → ℕ → ℂ}
    (hd : Desmonta P C N G)
    (hz : ∀ a ≤ N, ∀ g ≤ G, (∑ v, P a v g) = (a.factorial:ℂ)*Z a g)
    (hf : ∀ i < N, ∀ g ≤ G, (∑ u, C i u g) = ((i+1).factorial:ℂ)*F i g)
    (a : ℕ) (ha : a < N) (g : ℕ) (hg : g ≤ G) :
    ((a:ℂ)+1)*Z (a+1) g =
      ∑ i ∈ range (a+1), ((i:ℂ)+1) * estrella (F i) (Z (a-i)) g := by
  obtain ⟨e,he⟩ := hd a ha
  have par (i : ℕ) (hi : i ≤ a) :
      (∑ p : Γ i × Ω (a-i), estrella (C i p.1) (P (a-i) p.2) g) =
      ((i+1).factorial:ℂ)*(a-i).factorial*estrella (F i) (Z (a-i)) g := by
    unfold estrella
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Fintype.sum_prod_type]
    have hj' := mem_range.mp hj
    simp_rw [← mul_sum,← sum_mul]
    rw [hf i (by omega) j (by omega),hz (a-i) (by omega) (g-j) (by omega)]
    ring
  have hsum : (∑ v, P (a+1) v g) =
      ∑ S : Finset (Fin a), ((S.card+1).factorial:ℂ)*(a-S.card).factorial*
        estrella (F S.card) (Z (a-S.card)) g := by
    rw [← Equiv.sum_comp e (fun v => P (a+1) v g), Fintype.sum_sigma]
    refine sum_congr rfl fun S _ => ?_
    have hs : S.card ≤ a := by simpa using (card_le_univ S)
    rw [← par S.card hs]
    refine sum_congr rfl fun p _ => ?_
    exact he S p.1 p.2 g hg
  rw [hz (a+1) ha g hg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    porTamano a (fun i => ((i+1).factorial:ℂ)*(a-i).factorial*estrella (F i) (Z (a-i)) g)] at hsum
  apply mul_left_cancel₀ (show (a.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero a)
  rw [← mul_assoc,mul_comm (a.factorial:ℂ),hsum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc,precioDistinguido (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

end
end ReinasMarca
