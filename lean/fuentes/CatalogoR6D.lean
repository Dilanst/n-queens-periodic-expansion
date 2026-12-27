import CatalogoR6C

/-! Catálogo, cuarta parte: el coste acota el número de vértices y las valencias. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {D : Diagrama} (z : Ficha D)

theorem cuentaNudos (D : Diagrama) : D.puertosNudo.card = ∑ k ∈ range D.m, D.puertos k := by
  unfold Diagrama.puertosNudo
  rw [card_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [card_image_of_injective _ (fun i j h => (Puerto.nudo.inj h).2),card_range]
  · intro i _ j _ hij
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    obtain ⟨t',_,h⟩ := mem_image.mp hq
    exact hij (Puerto.nudo.inj h).1.symm

theorem cuentaSitios (D : Diagrama) : D.puertosSitio.card ≤ 4*D.q := by
  unfold Diagrama.puertosSitio
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ 4 fun i _ => card_image_le.trans ?_).trans ?_
  · exact (card_le_univ _).trans (by decide)
  · simp [mul_comm]

/-- Cada puerto de nudo se cobra en su enlace, en su sitio o en la marca. -/
theorem cobraNudos (hv : D.Valido) : D.puertosNudo.card + D.q ≤
    5*gradoSitios z + 2*gradoAuxiliar z + 2*(libres z).card := by
  have hsub : D.puertosNudo ⊆ D.Puertos := fun p hp =>
    mem_union_left _ (mem_union_right _ hp)
  have hn {p : Puerto} (hp : p ∈ D.puertosNudo) : p.esNudo = true := by
    obtain ⟨k,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    rfl
  have h1 : (D.puertosNudo.filter fun p => D.tipo p = .campo).card ≤ 2*D.k := by
    have : D.puertosNudo.filter (fun p => D.tipo p = .campo) ⊆ enlaces D ∪ (enlaces D).image D.par := by
      intro p hp
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      have hq := hsub hp
      obtain ⟨hr,hpp,_,ht⟩ := v_par hv hq
      rcases ReinasC2Pesos.Puertos.orienta D hv hq with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,hc,(mem_filter.mp h).2⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨_,mem_filter.mpr ⟨hr,ht.trans hc,(mem_filter.mp h).2⟩,hpp⟩)
    have h := (card_le_card this).trans (card_union_le _ _)
    have hi := card_image_le (s:=enlaces D) (f:=D.par)
    have e : (enlaces D).card = D.k := rfl
    omega
  have h2 : (D.puertosNudo.filter fun p => ¬ D.tipo p = .campo).card ≤ 4*D.q + (marcaIdentidad z).card := by
    let Y : Finset Puerto := if Puerto.marca ∈ D.Puertos ∧ Puerto.marca ∉ extremos z then {.marca} else ∅
    have hy : Y.card = (marcaIdentidad z).card := by
      unfold Y marcaIdentidad
      split <;> simp
    have hs : (D.puertosNudo.filter fun p => ¬ D.tipo p = .campo).image D.par ⊆ D.puertosSitio ∪ Y := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      have hid : D.tipo p = .identidad := by
        cases h : D.tipo p with
        | identidad => rfl
        | campo => exact (hc h).elim
      obtain ⟨hr,hpp,_,ht⟩ := v_par hv (hsub hp)
      have hx := (v_ident hv (hsub hp) hid).2
      rcases mem_union.mp hr with h|h
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ h
        · exact (hx ⟨hn hp,hn h⟩).elim
      · refine mem_union_right _ ?_
        have hm : D.par p = .marca := by
          unfold Diagrama.puertosMarca at h
          split at h <;> simp at h
          exact h
        have he : Puerto.marca ∉ extremos z := fun h' => by
          have := (mem_filter.mp h').2.1
          rw [← hm,ht,hid] at this
          cases this
        rw [hm] at hr
        simp only [Y]
        rw [if_pos ⟨hr,he⟩,hm]
        exact mem_singleton_self _
    have hi : Set.InjOn D.par (D.puertosNudo.filter fun p => ¬ D.tipo p = .campo) := by
      intro p hp q hq h
      rw [← (v_par hv (hsub (mem_filter.mp hp).1)).2.1,h,(v_par hv (hsub (mem_filter.mp hq).1)).2.1]
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [card_image_of_injOn hi] at h
    have := cuentaSitios D
    omega
  have h3 := filter_card_add_filter_neg_card_eq_card (s:=D.puertosNudo) (fun p => D.tipo p = .campo)
  obtain ⟨h4,h5,h6⟩ := puenteGrados z
  have h7 := (gradoSinTruncar z hv).1
  omega

theorem cobraVertices (hv : D.Valido) :
    D.q + D.m ≤ 5*gradoSitios z + 2*gradoAuxiliar z ∧
    ∀ k < D.m, D.puertos k ≤ 5*gradoSitios z + 2*gradoAuxiliar z + 2 := by
  have h := cobraNudos z hv
  rw [cuentaNudos] at h
  have hl : 2*(libres z).card = ∑ k ∈ range D.m, if k ∈ libres z then 2 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    congr 2
    ext k
    rw [mem_filter]
    exact ⟨fun h => ⟨(mem_filter.mp h).1,h⟩,fun h => h.2⟩
  constructor
  · have h1 : ∑ k ∈ range D.m, (1 + if k ∈ libres z then 2 else 0) ≤ ∑ k ∈ range D.m, D.puertos k := by
      refine sum_le_sum fun k hk => ?_
      have := v_puertos hv (mem_range.mp hk)
      split <;> omega
    rw [sum_add_distrib,← hl] at h1
    simp at h1
    omega
  · intro k hk
    have hk' := mem_range.mpr hk
    rw [← add_sum_erase _ _ hk'] at h hl
    have h1 : ∑ k ∈ (range D.m).erase k, (if k ∈ libres z then 2 else 0) ≤
        ∑ k ∈ (range D.m).erase k, D.puertos k := by
      refine sum_le_sum fun k hk => ?_
      have := v_puertos hv (mem_range.mp (mem_erase.mp hk).2)
      split <;> omega
    have h2 : (if k ∈ libres z then 2 else 0) ≤ 2 := by split <;> omega
    omega

/-- Fuera de la ventana de vértices y de valencias, el peso ya es cero. -/
theorem ventana {s : ℕ} {K : ℝ} (M : Motor s K) (hv : D.Valido) (a g : ℕ)
    (h : ReinasC2Pesos.Ventanas.peso M D a g ≠ 0) :
    D.q + D.m ≤ 5*a+2*g ∧ ∀ k < D.m, D.puertos k ≤ 5*a+2*g+2 := by
  obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero h
  have he := (mem_filter.mp hx).2
  have h1 := cobraVertices (fichasRed M.etiquetas D x) hv
  have e1 : gradoSitios (fichasRed M.etiquetas D x) = a := congrArg Prod.fst he
  have e2 : gradoAuxiliar (fichasRed M.etiquetas D x) = g := congrArg Prod.snd he
  rwa [e1,e2] at h1

end
end FilasR6.Cat
