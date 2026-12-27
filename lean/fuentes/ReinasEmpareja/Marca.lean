import ReinasRamas

/-! B5, con y sin marca. Se conservan los extremos de la cadena
cuadrática hasta decidir si su identidad fija un nudo o toca la marca.
El argumento se aplica a cada término, antes de sumar las asignaciones. -/
namespace ReinasEmpareja.Marca
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasUnica
open ReinasCoste ReinasRefina ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2600

section
variable {D : Diagrama} (A : Ficha D)

/-- Una identidad de la marca en el diagrama comprimido sigue siendo
una identidad después de abrir las aristas. -/
theorem conservaIdentidad : D.xb ≤ (marcaIdentidad A).card := by
  unfold Diagrama.xb
  split
  · rename_i h
    have hm := (marca_mem D).mpr h.1
    have hn : Puerto.marca ∉ extremos A := by
      intro he
      have hf := (mem_filter.mp he).2.1
      rw [h.2] at hf
      contradiction
    simp [marcaIdentidad,hm,hn]
  · exact Nat.zero_le _

/-- Sin sitios ordinarios, cada extremo de identidad de una cadena
no vacía consume o bien la marca, o bien la libertad de su nudo. -/
theorem extremoFijo (hq : D.q = 0) {v : Puerto} (hp : v ∈ D.Puertos)
    (ht : D.tipo v = .campo) (he : ¬ enCampo A v) :
    (D.xb < (marcaIdentidad A).card ∧ v = .marca) ∨
    ((libres A).card < D.m ∧ ∃ k t, v = .nudo k t ∧ k < D.m ∧ k ∉ libres A) := by
  cases v with
  | sitio i F =>
    have hi := ((sitio_mem D i F).mp hp).1
    omega
  | marca =>
    have hn : Puerto.marca ∉ extremos A := fun h => he (mem_filter.mp h).2
    exact Or.inl ⟨by simp [Diagrama.xb,ht,marcaIdentidad,hp,hn],rfl⟩
  | nudo k t =>
    obtain ⟨hk,hu⟩ := (nudo_mem D k t).mp hp
    have hn : k ∉ libres A := by
      intro h
      rcases (mem_filter.mp h).2 t hu with hf | ⟨hf,_⟩
      · exact he hf
      · rw [ht] at hf
        contradiction
    have hsub : libres A ⊂ range D.m := by
      refine ⟨filter_subset _ _,fun h => hn (h (mem_range.mpr hk))⟩
    have hlt := card_lt_card hsub
    rw [card_range] at hlt
    exact Or.inr ⟨hlt,k,t,rfl,hk,hn⟩

theorem costePositivo (hv : D.Valido) (hc : D.Conexo) (hg : gradoAuxiliar A = 1) :
    1 ≤ D.coste := by
  have h := (costeCeroFinal D hv hc).1
  have hz : D.coste ≠ 0 := fun e => by have := gradoCero A hv hc e; omega
  omega

/-- El grado auxiliar uno exige coste positivo. Por tanto, a grado (1,1), el sitio
es cuadrático y se encuentra dentro de una arista de campo. -/
theorem fijaSitio (hv : D.Valido) (hc : D.Conexo)
    (ha : gradoSitios A = 1) (hg : gradoAuxiliar A = 1)
    (hlib : (libres A).card ≤ D.f) : D.q = 0 := by
  obtain ⟨hl,_,hk⟩ := puenteGrados A
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hu := (gradoSinTruncar A hv).1
  have hi := conservaIdentidad A
  have hj := costePositivo A hv hc hg
  rw [Diagrama.coste] at hj
  omega

/-- A igualdad de grado, una identidad de extremo agota el presupuesto.
No pueden quedar tramos de campo dentro de la cadena ni tocar la marca.
La pérdida de una sola libertad obliga a que los dos nudos coincidan. -/
theorem retorno (hv : D.Valido) (hc : D.Conexo)
    (hq : D.q = 0) (hg : gradoAuxiliar A = 1)
    {p : Puerto} (hp : p ∈ enlaces D) (hl : longitud (A.cadena p) = 1)
    (hP : paresElementales A + 1 = D.k + (tramos (A.cadena p)).card) :
    D.coste = 1 ∧ tramos (A.cadena p) = ∅ ∧
      ∃ k t u, p = .nudo k t ∧ D.par p = .nudo k u := by
  obtain ⟨hmem,hcampo,horden⟩ := mem_filter.mp hp
  obtain ⟨hmem',hinv,hne,htipo⟩ := v_par hv hmem
  have hcampo' := htipo.trans hcampo
  have izq : enCampo A p ↔ 0 ∈ tramos (A.cadena p) := by
    simp [enCampo,hcampo,horden]
  have der : enCampo A (D.par p) ↔ 1 ∈ tramos (A.cadena p) := by
    simp [enCampo,hcampo',hinv,not_lt.mpr horden.le,hl]
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  have hu := (gradoSinTruncar A hv).1
  have hi := conservaIdentidad A
  have he : (libres A).card ≤ D.m := by
    simpa only [card_range] using (card_le_card
      (show libres A ⊆ range D.m from filter_subset _ _))
  have hj := costePositivo A hv hc hg
  have hj' : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
  have hzero : tramos (A.cadena p) = ∅ := by
    by_contra h
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have h₀ : 0 ∈ tramos (A.cadena p) := by
      apply izq.mp
      by_contra hn
      rcases extremoFijo A hq hmem hcampo hn with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
    have h₁ : 1 ∈ tramos (A.cadena p) := by
      apply der.mp
      by_contra hn
      rcases extremoFijo A hq hmem' hcampo' hn with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
    have h₂ : ({0,1} : Finset ℕ) ⊆ tramos (A.cadena p) :=
      insert_subset h₀ (singleton_subset_iff.mpr h₁)
    have ht := card_le_card h₂
    rw [show ({0,1} : Finset ℕ).card = 2 by decide] at ht
    omega
  have hno : ¬ enCampo A p := by simp [izq,hzero]
  have hno' : ¬ enCampo A (D.par p) := by simp [der,hzero]
  rcases extremoFijo A hq hmem hcampo hno with ⟨hb₁,hm₁⟩ | ⟨hf₁,k,t,ht,hk,hnk⟩ <;>
    rcases extremoFijo A hq hmem' hcampo' hno' with ⟨hb₂,hm₂⟩ | ⟨hf₂,l,u,hu',hl',hnl⟩
  · exact (hne (hm₂.trans hm₁.symm)).elim
  · omega
  · omega
  · have hkl : l = k := by
      by_contra hn
      have hn' : l ∉ insert k (libres A) := by simp [hn,hnl]
      have hsub : insert l (insert k (libres A)) ⊆ range D.m :=
        insert_subset (mem_range.mpr hl') (insert_subset (mem_range.mpr hk) (filter_subset _ _))
      have hc' := card_le_card hsub
      rw [card_insert_of_not_mem hn',card_insert_of_not_mem hnk,card_range] at hc'
      omega
    exact ⟨by omega,hzero,k,t,u,ht,by rw [hu',hkl]⟩

end

end
end ReinasEmpareja.Marca
