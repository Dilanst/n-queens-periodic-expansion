import ReinasNexos.Gas

namespace ReinasNexos.Factores
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


variable {κ : Type} {S U A : Finset κ} {Γ : Finset (Finset κ)}
    {D : κ → κ → Prop} {v f : Finset κ → ℝ}

/-- Los grupos de casillas se excluyen si alguna de sus líneas se toca. -/
def choque (D : κ → κ → Prop) (U V : Finset κ) : Prop :=
  ∃ i ∈ U, ∃ j ∈ V, D i j

theorem simetria (hs : Symmetric D) : Symmetric (choque D) := by
  rintro U V ⟨i,hi,j,hj,hij⟩
  exact ⟨j,hj,i,hi,hs hij⟩

def lista (A : Finset κ) := A.powerset.erase ∅

theorem pertenece : U ∈ lista A ↔ U.Nonempty ∧ U ⊆ A := by
  simp [lista,nonempty_iff_ne_empty]

def mon (v : Finset κ → ℝ) (U S : Finset κ) : ℝ :=
  if U ⊆ S then v U else 0

def valor (D : κ → κ → Prop) (v : Finset κ → ℝ)
    (Γ : Finset (Finset κ)) (S : Finset κ) :=
  Gas.Z (choque D) (mon v) Γ S

theorem restringe (D : κ → κ → Prop) (v : Finset κ → ℝ)
    (h₀ : lista S ⊆ Γ) (h₁ : ∀ T ∈ Γ, T.Nonempty) :
    valor D v Γ S = valor D v (lista S) S := by
  unfold valor Gas.Z
  symm
  refine sum_subset (fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans h₀)) ?_
  intro T hT hn
  obtain ⟨B,hB,hb⟩ := not_subset.mp (mt mem_powerset.mpr hn)
  have hne := h₁ B (mem_powerset.mp hT hB)
  have hx : ¬ B ⊆ S := fun h => hb (pertenece.mpr ⟨hne,h⟩)
  rw [prod_eq_zero hB (show mon v B S = 0 from if_neg hx),mul_zero]

theorem fuera (D : κ → κ → Prop) (h : ∀ T ∈ Γ, v T = f T) :
    valor D v Γ S = valor D f Γ S := by
  refine sum_congr rfl fun T ht => ?_
  refine congrArg (fun y : ℝ => legal (choque D) T * y) (prod_congr rfl ?_)
  intro U hu
  simp only [mon,h U (mem_powerset.mp ht hu)]

theorem cabeza (hs : Symmetric D) (hr : Reflexive D) (v : Finset κ → ℝ)
    (h : S.Nonempty) :
    valor D v (lista S) S = valor D v ((lista S).erase S) S + v S := by
  have hm : S ∈ lista S := pertenece.mpr ⟨h,Subset.refl _⟩
  have he : libre (choque D) S ((lista S).erase S) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro T ht
    obtain ⟨hx,hn⟩ := mem_filter.mp ht
    obtain ⟨⟨i,hi⟩,ht'⟩ := pertenece.mp (mem_erase.mp hx).2
    exact hn ⟨i,ht' hi,i,hi,hr i⟩
  unfold valor
  let B := (lista S).erase S
  have hx := Gas.borrar (i:=S) (A:=B) (w:=mon v)
    (simetria hs) (not_mem_erase _ _) S
  change libre (choque D) S B = ∅ at he
  have hB (T) : T ∈ B ↔ T ≠ S ∧ T ∈ lista S := mem_erase
  have heq : ∀ [DecidableEq (Finset κ)], insert S B = lista S := by
    intro inst
    ext T
    rw [mem_insert]
    rw [hB]
    by_cases e : T = S
    · simp [e,hm]
    simp [e]
  rw [@heq (fun a b => Classical.propDecidable (a = b)),he,Gas.vacio,mul_one] at hx
  exact hx.trans (congrArg (fun x => Gas.Z (choque D) (mon v) ((lista S).erase S) S + x)
    (show mon v S S = v S from if_pos (Subset.refl _)))

/-- La inversión es por tamaño de cara, sin dividir por una masa
que podría anularse. Cada grupo paga sólo lo que no explican los propios. -/
theorem existe (hs : Symmetric D) (hr : Reflexive D) (hf : f ∅ = 1) (m : ℕ) :
    ∃ v, ∀ S : Finset κ, S.card ≤ m → valor D v (lista S) S = f S := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,fun S hS => ?_⟩
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simp [valor,lista,Gas.vacio,hf]
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    let v := fun T : Finset κ => if T.card = m+1 then
      f T - valor D w ((lista T).erase T) T else w T
    have he (T : Finset κ) (ht : T.card ≤ m) : v T = w T := if_neg (by omega)
    refine ⟨v,fun S hS => ?_⟩
    by_cases hn : S.card ≤ m
    · rw [fuera (S:=S) (v:=v) (f:=w) (Γ:=lista S) D
        (fun T hT => he T ((card_le_card (pertenece.mp hT).2).trans hn)),hw S hn]
    have hc : S.card = m+1 := by omega
    have hx : S.Nonempty := card_pos.mp (by omega)
    have h₀ (T) (ht : T ∈ (lista S).erase S) : v T = w T := by
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(pertenece.mp ht').2,hne⟩)
      exact he T (by omega)
    rw [cabeza hs hr v hx,fuera D h₀,show v S = f S - valor D w ((lista S).erase S) S from if_pos hc]
    ring

theorem exacta (A : Finset κ) (hs : Symmetric D) (hr : Reflexive D) (hf : f ∅ = 1) :
    ∃ v, ∀ S ⊆ A, valor D v (lista A) S = f S := by
  obtain ⟨v,hv⟩ := existe hs hr hf A.card
  refine ⟨v,fun S hS => ?_⟩
  refine (restringe D v ?_ (fun T ht => (pertenece.mp ht).1)).trans (hv S (card_le_card hS))
  intro T ht
  exact pertenece.mpr ⟨(pertenece.mp ht).1,(pertenece.mp ht).2.trans hS⟩

def unionDe (T : Finset (Finset κ)) := T.biUnion id

theorem cubre {T : Finset (Finset κ)} : unionDe T ⊆ U ↔ ∀ V ∈ T, V ⊆ U := by
  constructor
  · exact fun h V hv _ hx => h (mem_biUnion.mpr ⟨V,hv,hx⟩)
  · intro h x hx
    obtain ⟨V,hv,hi⟩ := mem_biUnion.mp hx
    exact h V hv hi

def prodPeso (D : κ → κ → Prop) (v : Finset κ → ℝ) (T : Finset (Finset κ)) :=
  legal (choque D) T * ∏ j ∈ T, v j

theorem colapsa (D : κ → κ → Prop) (v : Finset κ → ℝ)
    (Γ : Finset (Finset κ)) (S : Finset κ) :
    valor D v Γ S = ∑ T ∈ Γ.powerset, if unionDe T ⊆ S then prodPeso D v T else 0 := by
  refine sum_congr rfl fun T _ => ?_
  by_cases h : unionDe T ⊆ S
  · rw [if_pos h]
    unfold prodPeso
    refine congrArg (fun y : ℝ => legal (choque D) T * y) (prod_congr rfl ?_)
    exact fun j hj => if_pos (cubre.mp h j hj)
  rw [if_neg h]
  rw [cubre] at h
  push_neg at h
  obtain ⟨j,hj,hn⟩ := h
  rw [prod_eq_zero hj (show mon v j S = 0 from if_neg hn),mul_zero]

theorem coef (D : κ → κ → Prop) (v : Finset κ → ℝ)
    (Γ : Finset (Finset κ)) (S : Finset κ) :
    diferenciaActiva (valor D v Γ) S =
      ∑ T ∈ Γ.powerset, if unionDe T = S then prodPeso D v T else 0 := by
  unfold diferenciaActiva
  simp_rw [colapsa,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => diferenciaZeta _

theorem pieza (hs : Bosque.conexa D U) (hn : U.Nonempty)
    {T : Finset (Finset κ)} (ht : T ⊆ lista A) (he : unionDe T = U)
    (hv : Oblicuas.vale (choque D) T) : T = {U} := by
  have hsub := cubre.mp (show unionDe T ⊆ U from he.le)
  have h (V) (hV : V ∈ T) : V = U := by
    by_contra hne
    obtain ⟨a,ha,b,hb,hd⟩ := hs V (hsub V hV) (pertenece.mp (ht hV)).1 hne
    obtain ⟨ha',hna⟩ := mem_sdiff.mp ha
    obtain ⟨W,hw,hw'⟩ := mem_biUnion.mp (show a ∈ unionDe T from he.symm ▸ ha')
    have hwv : W ≠ V := by intro e; subst W; exact hna hw'
    exact hv W hw V hV hwv ⟨a,hw',b,hb,hd⟩
  obtain ⟨a,ha⟩ := hn
  obtain ⟨W,hw,_⟩ := mem_biUnion.mp (show a ∈ unionDe T from he.symm ▸ ha)
  ext V
  rw [mem_singleton]
  exact ⟨h V,fun e => (e.trans (h W hw).symm).symm ▸ hw⟩

theorem conexa (hf : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hu : U ⊆ A) (hn : U.Nonempty) (hs : Bosque.conexa D U) :
    v U = diferenciaActiva f U := by
  have h : diferenciaActiva f U = diferenciaActiva (valor D v (lista A)) U := by
    refine sum_congr rfl fun S hs' => ?_
    rw [hf S ((mem_powerset.mp hs').trans hu)]
  rw [h,coef,sum_eq_single_of_mem {U} (mem_powerset.mpr
    (singleton_subset_iff.mpr (pertenece.mpr ⟨hn,hu⟩)))]
  · simp [unionDe,prodPeso,Oblicuas.sola]
  intro T hT ht
  by_cases he : unionDe T = U
  · rw [if_pos he]
    have hh : ¬Oblicuas.vale (choque D) T :=
      fun hw => ht (pieza hs hn (mem_powerset.mp hT) he hw)
    simp [prodPeso,legal,hh]
  rw [if_neg he]

end
end ReinasNexos.Factores
