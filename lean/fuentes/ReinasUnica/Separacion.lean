import ReinasMarca

namespace ReinasUnica
open Finset ReinasMarca ReinasCorrespondencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Producto por grado de Taylor y grado auxiliar, ambos ordinarios
    después de dividir por el factorial de los nombres de Taylor. -/
def prodZ (A B : ℕ → ℕ → ℂ) (a g : ℕ) :=
  ∑ i ∈ Finset.range (a+1), ReinasCorrespondencia.estrella (A i) (B (a-i)) g

variable {Ω Ψ Γ Δ : ℕ → Type}
  {P : ∀ a, Ω a → ℕ → ℂ} {Q : ∀ a, Ψ a → ℕ → ℂ}
  {C : ∀ i, Γ i → ℕ → ℂ} {D : ∀ i, Δ i → ℕ → ℂ}
  {Y₀ Y₁ V U : ℕ → ℕ → ℂ} {N G : ℕ}

/-- En Ψ hay exactamente una marca externa a los nombres de Taylor.
    Γ es su componente y Ω el resto sin marca. El subconjunto S recorre
    los a nombres, incluido S = ∅ aun si a = 0. -/
def CortaMarca (P : ∀ a, Ω a → ℕ → ℂ) (Q : ∀ a, Ψ a → ℕ → ℂ)
    (C : ∀ i, Γ i → ℕ → ℂ) (N G : ℕ) : Prop :=
  ∀ a ≤ N, ∃ e : Separadas Ω Γ a ≃ Ψ a,
    ∀ (S : Finset (Fin a)) u v, ∀ g ≤ G,
      Q a (e ⟨S,u,v⟩) g = estrella (C S.card u) (P (a-S.card) v) g

variable [∀ a, Fintype (Ω a)] [∀ a, Fintype (Ψ a)]
  [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]

/-- La elección de los nombres de la componente marcada cancela los
    dos factoriales, sin el factor i+1 de una inserción distinguida. -/
theorem porMarca (hd : CortaMarca P Q C N G)
    (h0 : ∀ a ≤ N, ∀ g ≤ G, (∑ v, P a v g) = (a.factorial:ℂ)*Y₀ a g)
    (h1 : ∀ a ≤ N, ∀ g ≤ G, (∑ v, Q a v g) = (a.factorial:ℂ)*Y₁ a g)
    (hv : ∀ i ≤ N, ∀ g ≤ G, (∑ u, C i u g) = (i.factorial:ℂ)*V i g)
    (a : ℕ) (ha : a ≤ N) (g : ℕ) (hg : g ≤ G) :
    Y₁ a g = prodZ V Y₀ a g := by
  obtain ⟨e,he⟩ := hd a ha
  have par (i : ℕ) (hi : i ≤ a) :
      (∑ p : Γ i × Ω (a-i), estrella (C i p.1) (P (a-i) p.2) g) =
        (i.factorial:ℂ)*(a-i).factorial*estrella (V i) (Y₀ (a-i)) g := by
    unfold estrella
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,← sum_mul]
    rw [hv i (hi.trans ha) j (by omega),h0 (a-i) (by omega) (g-j) (by omega)]
    ring
  let F := fun i : ℕ => (i.factorial:ℂ)*(a-i).factorial*estrella (V i) (Y₀ (a-i)) g
  apply mul_left_cancel₀ (show (a.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero a)
  rw [← h1 a ha g hg,← Equiv.sum_comp e (fun w => Q a w g),Fintype.sum_sigma]
  trans ∑ S : Finset (Fin a), F S.card
  · refine sum_congr rfl fun S _ => ?_
    have hs : S.card ≤ a := by simpa using card_le_univ S
    unfold F
    rw [← par S.card hs]
    exact sum_congr rfl fun p _ => he S p.1 p.2 g hg
  rw [porTamano,prodZ,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hc : (a.choose i:ℂ)*i.factorial*(a-i).factorial = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold F
  rw [← mul_assoc,← mul_assoc,hc]

/-- En ausencia de marca se distingue uno de los a+1 nombres. U i
    representa la componente de i+1 nombres con divisor (i+1)!. -/
theorem porInsercion (hd : Desmonta P D N G)
    (h0 : ∀ a ≤ N, ∀ g ≤ G, (∑ v, P a v g) = (a.factorial:ℂ)*Y₀ a g)
    (hu : ∀ i < N, ∀ g ≤ G, (∑ u, D i u g) = ((i+1).factorial:ℂ)*U i g)
    (a : ℕ) (ha : a < N) (g : ℕ) (hg : g ≤ G) :
    ((a:ℂ)+1)*Y₀ (a+1) g =
      ∑ i ∈ range (a+1), ((i:ℂ)+1) * estrella (U i) (Y₀ (a-i)) g :=
  componenteMarcada hd h0 hu a ha g hg

end
end ReinasUnica
