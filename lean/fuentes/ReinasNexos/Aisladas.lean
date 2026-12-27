import ReinasNexos.Factores

namespace ReinasNexos.Aisladas
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


open Factores

variable {κ : Type} {A U : Finset κ} {D E : κ → κ → Prop} {f v : Finset κ → ℝ}
  {i : κ}

/-- Una casilla aislada anula la actividad incluso cuando la exclusión
entre grupos tiene más aristas que la relación oblicua. -/
theorem anula (hr : Reflexive E) (B : Finset κ)
    (hf : ∀ S ⊆ A, valor E v (lista A) S = f S)
    (hz : ∀ S ⊆ B, i ∈ S → (∀ j ∈ B, E i j → j ∈ S) → diferenciaActiva f S = 0)
    (hu : U ⊆ A) (hi : i ∈ U) (hub : U ⊆ B) (hD : ∀ j ∈ B, E i j → j ∈ U) :
    v U = 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have he : diferenciaActiva (valor E v (lista A)) U = 0 := by
      refine Eq.trans ?_ (hz U hub hi hD)
      exact sum_congr rfl fun S hs => by rw [hf S ((mem_powerset.mp hs).trans hu)]
    rw [coef,sum_eq_single_of_mem {U} (mem_powerset.mpr
      (singleton_subset_iff.mpr (pertenece.mpr ⟨⟨i,hi⟩,hu⟩)))] at he
    · simpa [unionDe,prodPeso,Oblicuas.sola] using he
    intro T hT hn
    by_cases hx : unionDe T = U
    · rw [if_pos hx]
      have hs := cubre.mp (show unionDe T ⊆ U from hx.le)
      obtain ⟨W,hw,hwi⟩ := mem_biUnion.mp (show i ∈ unionDe T from hx.symm ▸ hi)
      by_cases hv : Oblicuas.vale (choque E) T
      · have hw' : W ≠ U := by
          intro eq
          subst W
          apply hn
          ext V
          rw [mem_singleton]
          refine ⟨fun hV => ?_,fun e => e.symm ▸ hw⟩
          by_contra ne
          obtain ⟨a,ha⟩ := (pertenece.mp (mem_powerset.mp hT hV)).1
          exact hv V hV U hw ne ⟨a,ha,a,hs V hV ha,hr a⟩
        have hwz : v W = 0 := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hs W hw,hw'⟩)
          ((hs W hw).trans hu) hwi ((hs W hw).trans hub) (by
            intro j hj hed
            obtain ⟨L,hl,hj'⟩ := mem_biUnion.mp (show j ∈ unionDe T from hx.symm ▸ hD j hj hed)
            by_contra he
            have hne : W ≠ L := fun e => he (e.symm ▸ hj')
            exact hv W hw L hl hne ⟨i,hwi,j,hj',hed⟩)
        unfold prodPeso
        rw [prod_eq_zero hw hwz,mul_zero]
      simp [prodPeso,legal,hv]
    rw [if_neg hx]

def cubierta (D : κ → κ → Prop) (U : Finset κ) :=
  ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ D i j

theorem minimo (hs : Symmetric D) (hc : cubierta D U) (hn : ¬Bosque.conexa D U) :
    4 ≤ U.card := by
  unfold Bosque.conexa at hn
  push_neg at hn
  obtain ⟨S,hsu,⟨b,hb⟩,hne,hsep⟩ := hn
  obtain ⟨a,ha,has⟩ := not_subset.mp (show ¬ U ⊆ S from fun h =>
    hne (Subset.antisymm hsu h))
  obtain ⟨x,hx,hxa,ha'⟩ := hc a ha
  obtain ⟨y,hy,hyb,hb'⟩ := hc b (hsu hb)
  have hxs : x ∉ S := fun h => hsep a (mem_sdiff.mpr ⟨ha,has⟩) x h ha'
  have hys : y ∈ S := by
    by_contra hy'
    exact hsep y (mem_sdiff.mpr ⟨hy,hy'⟩) b hb (hs hb')
  have h₁ : 2 ≤ S.card := by
    exact one_lt_card.mpr ⟨y,hys,b,hb,hyb⟩
  have h₂ : 2 ≤ (U \ S).card := by
    exact one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxs⟩,a,mem_sdiff.mpr ⟨ha,has⟩,hxa⟩
  rw [Finset.card_sdiff hsu] at h₂
  omega

theorem sola (hs : Symmetric D) (hi : i ∈ U) (h : ∀ j ∈ U, j ≠ i → ¬ D i j) :
    diferenciaActiva (legal D) U = 0 := by
  have hzero := Oblicuas.aislada hs (not_mem_erase i U)
    (fun j hj => h j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  rwa [insert_erase hi] at hzero

open Local (Sitio Cotas)
variable {s : ℕ} {C K α : ℝ} {A₀ : Finset (Sitio s)}
    {D₀ : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P v₀ : Finset (Sitio s) → ℝ}

theorem fisica (h : Cotas A₀ D₀ M P C K α) (hs : Symmetric D₀)
    (hf : ∀ S ⊆ A₀, valor (Vecinos.incompatible D₀) v₀ (lista A₀) S =
      activaMenor M (legal D₀) S)
    {T : Finset (Sitio s)} (ht : T ⊆ A₀) (hn : v₀ T ≠ 0) :
    cubierta D₀ T := by
  intro a ha
  by_contra hx
  push_neg at hx
  apply hn
  refine anula (E:=Vecinos.incompatible D₀) (fun i => Or.inl rfl) T hf ?_ ht ha
    (Subset.refl _) (fun _ h' _ => h')
  intro S hst hS _
  rw [(h.activacion (legal D₀) (Oblicuas.vacio D₀)).2 S]
  rw [sola hs hS (fun j hj => hx j (hst hj)),zero_mul]

/-- Un par que comparte eje tiene que quedar en la misma pieza.
Su menor nulo anula la pieza entera. -/
theorem ejes (h : Cotas A₀ D₀ M P C K α)
    (hf : ∀ S ⊆ A₀, valor (Vecinos.incompatible D₀) v₀ (lista A₀) S =
      activaMenor M (legal D₀) S)
    {T : Finset (Sitio s)} (ht : T ⊆ A₀) (hn : v₀ T ≠ 0) :
    ejesLibres T := by
  have no (a b : Sitio s) (ha : a ∈ T) (hb : b ∈ T) (hx : a.1 = b.1 ∨ a.2 = b.2) :
      a = b := by
    by_contra heq
    apply hn
    refine anula (E:=Vecinos.incompatible D₀) (fun i => Or.inl rfl) T hf ?_ ht ha
      (Subset.refl _) (fun _ h' _ => h')
    intro S _ has hb'
    have hbs := hb' b hb (hx.imp (fun e => e) (fun e => Or.inl e))
    have herr : ¬ejesLibres S := by
      intro hel
      apply heq
      rcases hx with h₁|h₂
      · exact hel.1 has hbs h₁
      · exact hel.2 has hbs h₂
    rw [(h.activacion (legal D₀) (Oblicuas.vacio D₀)).2 S,h.ley,pIncluye,
      imposiblePerm M herr,zero_div,mul_zero]
  exact ⟨fun a ha b hb he => no a b ha hb (.inl he),
    fun a ha b hb he => no a b ha hb (.inr he)⟩

end
end ReinasNexos.Aisladas
