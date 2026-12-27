import ReinasDiscos.Catalogo

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}
open ReinasCoste (v_par v_ident v_puertos marca_mem sitio_mem nudo_mem orden_inj)

theorem campoSinSitios (A : Ficha D) (hv : D.Valido) (ha : gradoSitios A = 0)
    {p : Puerto} (hp : p ∈ D.Puertos) (ht : D.tipo p = .campo) : enCampo A p := by
  have hb := (puenteGrados A).1
  have hq (u : Puerto) (hu : u ∈ enlaces D) : longitud (A.cadena u) = 0 := by
    have t : longitud (A.cadena u) ≤ longitudTotal A :=
      single_le_sum (f := fun i => longitud (A.cadena i)) (fun _ _ => Nat.zero_le _) hu
    omega
  refine ⟨ht,?_⟩
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  split
  next h => simp [tramos, hq p (mem_filter.mpr ⟨hp,ht,h⟩)]
  next h =>
    have ho : (D.par p).orden < (D.par (D.par p)).orden := by
      rw [hpp]
      have := show p.orden ≠ (D.par p).orden from fun e => hne (orden_inj e).symm
      omega
    simp [tramos,hq (D.par p) (mem_filter.mpr ⟨hp',htt.trans ht,ho⟩)]

theorem libresSinSitios (A : Ficha D) (hv : D.Valido) (ha : gradoSitios A = 0) :
    libres A = range D.m := by
  refine filter_eq_self.mpr ?_
  intro i hi t ht
  have hq := (puenteGrados A).1
  have hp := (nudo_mem D i t).mpr ⟨mem_range.mp hi,ht⟩
  cases h : D.tipo (.nudo i t) with
  | campo => exact Or.inl (campoSinSitios A hv ha hp h)
  | identidad =>
    refine Or.inr ⟨rfl,?_⟩
    have u := (v_par hv hp).1
    have v := (v_ident hv hp h).2
    cases he : D.par (.nudo i t) with
    | sitio j f =>
      rw [he,sitio_mem] at u
      omega
    | nudo j l =>
      rw [he] at v
      exact (v ⟨rfl,rfl⟩).elim
    | marca => rfl

/-- El límite de tres puertos es forzoso en todo nudo libre si hay
    una marca de grado uno. Se cuentan también los puertos posteriores
    al tercero para excluir nudos de valencia superior. -/
theorem libreCubico (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) {i : ℕ} (hi : i ∈ libres A) : D.puertos i = 3 := by
  let S := (range (D.puertos i)).image (Puerto.nudo i)
  have hs : S.card = D.puertos i := by
    have hin : Function.Injective (Puerto.nudo i) := fun _ _ e => (Puerto.nudo.inj e).2
    unfold S
    rw [card_image_of_injective _ hin,card_range]
  have hsub : S ⊆ extremos A ∪ marcaIdentidad A := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    have ht' := mem_range.mp ht
    have hmem := (nudo_mem D i t).mpr ⟨mem_range.mp (mem_filter.mp hi).1,ht'⟩
    rcases (mem_filter.mp hi).2 t ht' with h | ⟨he, hx⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hmem,h⟩)
    · obtain ⟨hm',hpar,_,htipo⟩ := v_par hv hmem
      rw [hx] at hm' hpar htipo
      have hno : Puerto.marca ∉ extremos A := fun h' => by
        have hc := (mem_filter.mp h').2.1
        rw [htipo,he] at hc
        contradiction
      exact mem_union_right _ (by rw [marcaIdentidad, if_pos ⟨hm',hno⟩,hpar];simp)
  have h2 : marcaCampo A ⊆ extremos A := by
    unfold marcaCampo
    split
    · exact singleton_subset_iff.mpr (by assumption)
    · exact empty_subset _
  have dis : Disjoint S (marcaCampo A) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    unfold marcaCampo at h
    split at h <;> simp at h
  have hh : S ∪ marcaCampo A ⊆ extremos A ∪ marcaIdentidad A :=
    union_subset hsub (h2.trans subset_union_left)
  have h4 := (card_le_card hh).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis, hs] at h4
  have hp := extremosLe A hv
  have hlow := v_puertos hv (mem_range.mp (mem_filter.mp hi).1)
  have hma := conservaMarca A
  rw [unaMarca hm] at hma
  have hgr := (gradoSinTruncar A hv).1
  have hu := (rangoMarcado A hv hm).2.1
  omega

theorem unicoCubico (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none)
    (ha : gradoSitios A = 0) (hg : gradoAuxiliar A = 1) :
    D.q = 0 ∧ longitudTotal A = 0 ∧ D.m = 1 ∧ D.puertos 0 = 3 ∧
    ∃ t < 3, D.par .marca = .nudo 0 t := by
  have hb := (puenteGrados A).1
  have hq : D.q = 0 := by omega
  have hmark : Puerto.marca ∈ D.Puertos := by
    rw [marca_mem]; cases he : D.marca with
    | none => exact (hm he).elim
    | some f => rfl
  obtain ⟨hp,_,hne,_⟩ := v_par hv hmark
  have hu := (rangoMarcado A hv hm).2.1
  rw [libresSinSitios A hv ha,card_range] at hu
  cases he : D.par .marca with
  | sitio j f =>
    rw [he,sitio_mem] at hp
    omega
  | marca => exact (hne he).elim
  | nudo i t =>
    rw [he,nudo_mem] at hp
    have hi : i = 0 := by omega
    subst i
    have ht := libreCubico A hv hm hg (i := 0)
      (by rw [libresSinSitios A hv ha]; exact mem_range.mpr hp.1)
    exact ⟨hq,by omega,by omega,ht,t,by omega,rfl⟩

end
end ReinasDiscos
