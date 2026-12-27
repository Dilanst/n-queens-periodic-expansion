import ReinasC2Soportes

/-! Resto exacto por borrados sucesivos. La elección de los fondos es
simultánea para todas las funciones, incluidos los sumandos con signo. -/
namespace ReinasC2Comparacion.Borde
open Finset ReinasInserta
open ReinasRamas.Perdidas (diferenciaInserta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000

variable {ι : Type} {A : Finset ι} {i : ι}

def seccion (H : Finset ι → ℝ) (V U : Finset ι) :=
  diferenciaActiva (fun W => H (W ∪ V)) U

def bajo (A : Finset ι) (k : ℕ) (H : Finset ι → ℝ) :=
  ∑ U ∈ A.powerset, if U.card < k then diferenciaActiva H U else 0

def frente (A : Finset ι) (k : ℕ) (v : Finset ι → Finset ι) (H : Finset ι → ℝ) :=
  ∑ U ∈ A.powerset, if U.card = k then seccion H (v U) U else 0

def Regla (A : Finset ι) (k : ℕ) (v : Finset ι → Finset ι) : Prop :=
  (∀ U ⊆ A, U.card = k → v U ⊆ A ∧ Disjoint U (v U)) ∧
  ∀ H, H A = bajo A k H + frente A k v H

def paso (i : ι) (H : Finset ι → ℝ) (S : Finset ι) := H (insert i S) - H S

theorem separa (hi : i ∉ A) (k : ℕ) (H : Finset ι → ℝ) :
    bajo (insert i A) (k+1) H = bajo A (k+1) H + bajo A k (paso i H) := by
  unfold bajo
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hu => ?_
  have hn : i ∉ U := fun hh => hi (mem_powerset.mp hu hh)
  simp only [card_insert_of_not_mem hn,Nat.succ_lt_succ_iff,diferenciaInserta hn]
  rfl

def cose (i : ι) (v w : Finset ι → Finset ι) (U : Finset ι) :=
  if i ∈ U then w (U.erase i) else v U

theorem separaFrente (hi : i ∉ A) (k : ℕ) (v w : Finset ι → Finset ι) (H : Finset ι → ℝ) :
    frente (insert i A) (k+1) (cose i v w) H =
      frente A (k+1) v H + frente A k w (paso i H) := by
  unfold frente
  rw [sum_powerset_insert hi]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun U hu => ?_
    have hn : i ∉ U := fun hh => hi (mem_powerset.mp hu hh)
    simp only [cose,hn,if_false]
  · refine sum_congr rfl fun U hu => ?_
    have hn : i ∉ U := fun hh => hi (mem_powerset.mp hu hh)
    simp only [card_insert_of_not_mem hn,Nat.succ.injEq,cose,mem_insert_self,if_true,
      erase_insert hn,seccion,diferenciaInserta hn,paso,insert_union]

theorem junta {k : ℕ} {v w : Finset ι → Finset ι} (hi : i ∉ A)
    (h : Regla A (k+1) v) (g : Regla A k w) :
    Regla (insert i A) (k+1) (cose i v w) := by
  constructor
  · intro U hu hk
    by_cases he : i ∈ U
    · rw [cose,if_pos he]
      have hs : U.erase i ⊆ A := fun j hj =>
        (mem_insert.mp (hu (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      obtain ⟨hp,hd⟩ := g.1 _ hs (by rw [card_erase_of_mem he,hk];omega)
      refine ⟨hp.trans (subset_insert _ _), disjoint_left.mpr ?_⟩
      intro j hj h'
      have hne : j ≠ i := fun e => hi (e ▸ hp h')
      exact disjoint_left.mp hd (mem_erase.mpr ⟨hne,hj⟩) h'
    · rw [cose,if_neg he]
      have hs : U ⊆ A := fun j hj =>
        (mem_insert.mp (hu hj)).resolve_left (fun e => he (e ▸ hj))
      obtain ⟨hp,hd⟩ := h.1 U hs hk
      exact ⟨hp.trans (subset_insert _ _),hd⟩
  · intro H
    rw [separa hi,separaFrente hi]
    have he := g.2 (paso i H)
    change H (insert i A) - H A = _ at he
    linarith only [he,h.2 H]

theorem existe (A : Finset ι) (k : ℕ) : ∃ v, Regla A k v := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    refine ⟨fun _ => ∅,fun U h _ => ⟨Subset.refl _,by simp⟩,fun H => ?_⟩
    cases k <;> simp [bajo,frente,seccion,diferenciaActiva]
  | @insert i A hi ih =>
    cases k with
    | zero =>
      refine ⟨fun _ => insert i A,?_,fun H => ?_⟩
      · intro U _ hk
        rw [card_eq_zero.mp hk]
        exact ⟨Subset.refl _,by simp⟩
      · have he : (∅ : Finset ι) ∈ (insert i A).powerset := by simp
        unfold bajo frente
        simp only [Nat.not_lt_zero,if_false,sum_const_zero,zero_add]
        rw [sum_eq_single_of_mem ∅ he]
        · simp [seccion,diferenciaActiva]
        · intro U _ hu
          simp only [card_eq_zero,if_neg hu]
    | succ k =>
      obtain ⟨v,hv⟩ := ih (k+1)
      obtain ⟨w,hw⟩ := ih k
      exact ⟨cose i v w,junta hi hv hw⟩

theorem capa (A : Finset ι) (k : ℕ) (v : Finset ι → Finset ι) (H : Finset ι → ℝ) :
    frente A k v H = ∑ U ∈ A.powersetCard k, seccion H (v U) U := by
  rw [frente,← sum_filter,powersetCard_eq_filter]

theorem cota {k : ℕ} {v : Finset ι → Finset ι} {E : ℝ} {H : Finset ι → ℝ}
    (hv : Regla A k v)
    (h : ∀ U ⊆ A, U.card = k → ∀ V ⊆ A, Disjoint U V → |seccion H V U| ≤ E) :
    |frente A k v H| ≤ (A.card.choose k : ℝ) * E := by
  rw [capa]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ A.powersetCard k, E := by
      refine sum_le_sum fun U hU => ?_
      have ⟨ha,hk⟩ := mem_powersetCard.mp hU
      exact h _ ha hk _ (hv.1 U ha hk).1 (hv.1 U ha hk).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]

end
end ReinasC2Comparacion.Borde
