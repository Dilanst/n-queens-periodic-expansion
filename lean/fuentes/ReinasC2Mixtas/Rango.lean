import ReinasC2Mixtas.Ternas
import ReinasC2Mixtas.Doble

/-! Los dos sitios repetidos aportan dos restricciones independientes.
La identidad que toca el sitio simple aporta exactamente una más. -/
namespace ReinasC2Mixtas.Ternas.Terna
open Finset ReinasCoste ReinasCoste.Diagrama
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2600

variable (p : Terna)

theorem unidos : p.red.Mismo p.u p.v := by
  have he (F : Fam) (h : F ∈ univ.erase p.l) :
      ecu p.red F p.u p.v ∈ Submodule.span ℝ p.red.Ecu := by
    have hF := (mem_erase.mp h).1
    apply rg_unido_mem
    simp [Unido,red,u,v,hF]
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (univ.erase p.l).card by
    rw [Doble.tres]; decide)
  exact rg_mismo_dos hab (he a ha) (he b hb)

theorem lado (ht : p.t = .identidad) :
    ecu p.red p.h p.z p.u ∈ Submodule.span ℝ p.red.Ecu := by
  apply rg_unido_mem
  have hl := p.igual ht
  simp [Unido,red,z,u,p.fh.symm,p.gh.symm,ht,← hl]

theorem clasifica (F : Fam) (i j : Fin p.red.q) (h : p.red.Unido F i j) :
    (i = p.u ∧ j = p.v) ∨ (i = p.v ∧ j = p.u) ∨
    (p.t = .identidad ∧ F = p.h ∧ ((i = p.z ∧ j = p.u) ∨ (i = p.u ∧ j = p.z))) := by
  have hi : i = p.z ∨ i = p.u ∨ i = p.v := by
    have he : i.val < 3 := i.isLt
    simp only [Fin.ext_iff,z,u,v]
    omega
  rcases hi with rfl|rfl|rfl
  · have hd := h.2.2.1
    simp [red,z] at hd
    rcases hd with rfl|rfl|rfl
    · simp [Unido,red,z] at h
    · simp [Unido,red,z] at h
    · have ht := h.2.2.2.2.1
      simp [red,z,p.fh.symm,p.gh.symm] at ht
      have he := h.2.2.2.2.2.2
      simp [red,z,p.fh.symm,p.gh.symm] at he
      exact Or.inr (Or.inr ⟨ht,rfl,Or.inl ⟨rfl,Fin.ext he.1.symm⟩⟩)
  · have he := h.2.2.2.2.2.2
    by_cases hf : F = p.l
    · subst F
      have ht := h.2.2.2.2.1
      simp [red,u] at ht
      simp [red,u] at he
      exact Or.inr (Or.inr ⟨ht,he.2.symm,Or.inr ⟨rfl,Fin.ext he.1.symm⟩⟩)
    · simp [red,u,hf] at he
      exact Or.inl ⟨rfl,Fin.ext he.symm⟩
  · have hd := h.2.2.1
    simp [red,v] at hd
    have he := h.2.2.2.2.2.2
    simp [red,v,hd] at he
    exact Or.inr (Or.inl ⟨rfl,Fin.ext he.symm⟩)

theorem contiene (S : Submodule ℝ (p.red.Coord → ℝ))
    (h0 : dif p.red 0 p.u p.v ∈ S) (h1 : dif p.red 1 p.u p.v ∈ S)
    (h2 : p.t = .identidad → ecu p.red p.h p.z p.u ∈ S) :
    Submodule.span ℝ p.red.Ecu ≤ S := by
  have he (F : Fam) : ecu p.red F p.u p.v ∈ S := by
    rw [ecu_eq_dif]
    exact S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)
  have sym (F : Fam) (a b : Fin p.red.q) : ecu p.red F b a = -ecu p.red F a b := by
    funext j
    simp only [ecu,Pi.neg_apply,neg_sub]
  rw [Submodule.span_le]
  rintro _ ⟨F,i,j,h,rfl⟩
  rcases p.clasifica F i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨ht,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact he F
  · rw [sym F p.u p.v]; exact S.neg_mem (he F)
  · exact h2 ht
  · rw [sym p.h p.z p.u]; exact S.neg_mem (h2 ht)

theorem rangoExacto : p.red.rango = if p.t = .identidad then 3 else 2 := by
  have huv : p.u ≠ p.v := by simp [u,v,Fin.ext_iff]
  have hvz : p.v ≠ p.z := by simp [v,z,Fin.ext_iff]
  have hzu : p.z ≠ p.u := by simp [z,u,Fin.ext_iff]
  have hm := p.unidos
  unfold Diagrama.rango
  split
  next ht =>
    let b := ![dif p.red 0 p.u p.v,dif p.red 1 p.u p.v,ecu p.red p.h p.z p.u]
    have heq : Submodule.span ℝ p.red.Ecu = Submodule.span ℝ (Set.range b) := by
      apply le_antisymm
      · exact p.contiene _ (Submodule.subset_span ⟨0,rfl⟩)
          (Submodule.subset_span ⟨1,rfl⟩) (fun _ => Submodule.subset_span ⟨2,rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        fin_cases i
        · exact hm.1
        · exact hm.2
        · exact p.lado ht
    have hl : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      simp only [Fin.sum_univ_succ] at ha
      have h0 := congrFun ha (p.v,0)
      have h1 := congrFun ha (p.v,1)
      simp [b,dif,ecu,huv.symm,hvz] at h0 h1
      have h2 : a 2 = 0 := by
        have hR := congrFun ha (p.z,0)
        have hC := congrFun ha (p.z,1)
        cases hf : p.h <;> simp [b,dif,ecu,hf,cf,hzu,hvz.symm] at hR hC <;> assumption
      fin_cases i <;> first | exact h0 | exact h1 | exact h2
    rw [heq,finrank_span_eq_card hl,Fintype.card_fin]
  next ht =>
    let b := ![dif p.red 0 p.u p.v,dif p.red 1 p.u p.v]
    have heq : Submodule.span ℝ p.red.Ecu = Submodule.span ℝ (Set.range b) := by
      apply le_antisymm
      · exact p.contiene _ (Submodule.subset_span ⟨0,rfl⟩)
          (Submodule.subset_span ⟨1,rfl⟩) (fun h => (ht h).elim)
      · rw [Submodule.span_le]
        rintro _ ⟨i,rfl⟩
        fin_cases i
        · exact hm.1
        · exact hm.2
    have hl : LinearIndependent ℝ b := by
      unfold b
      rw [LinearIndependent.pair_iff]
      intro a c h
      have h0 := congrFun h (p.u,0)
      have h1 := congrFun h (p.u,1)
      simp [dif,huv] at h0 h1
      exact ⟨h0,h1⟩
    rw [heq,finrank_span_eq_card hl,Fintype.card_fin]

end
end ReinasC2Mixtas.Ternas.Terna
