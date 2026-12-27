import ReinasCatalogo.Fuente

/-! Restricción al bloque vivo sin variar el corte de exceso. -/
namespace ReinasCatalogo.Bloque
open ReinasFisica.Coordenadas ReinasCatalogo.Masa ReinasCatalogo.Piernas
open ReinasExtraccion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

variable {ι η : Type} [Fintype ι] [Fintype η] {e : η → ι} {w : ι → ℂ}

def carga (e : η → ι) (w : ι → ℂ) :=
  (∀ i, w (e i) = 1) ∧ ∀ i, i ∉ Set.range e → w i = 0

theorem lista (he : Function.Injective e) (hw : carga e w)
    (K : ι → ι → ℂ) (p : ℕ) (c : Composition (2*p)) :
    Piernas.junta w K p c = Piernas.junta (fun _ : η => (1:ℂ)) (fun i j => K (e i) (e j)) p c := by
  let g : (Fin c.length → η) → (Fin c.length → ι) := fun f i => e (f i)
  have hg : Function.Injective g := fun f t ht => funext fun i => he (congrFun ht i)
  have hs : (etiquetas η c.length).image g ⊆ etiquetas ι c.length := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨mem_univ _,he.comp (mem_filter.mp ht).2⟩
  unfold Piernas.junta
  rw [← sum_subset hs, sum_image hg.injOn]
  · apply sum_congr rfl
    intro f _
    simp only [vertice,g,hw.1]
  · intro f hf hout
    have hx : ∃ i, f i ∉ Set.range e := by
      by_contra! ha
      have ha' : ∀ i, ∃ y, e y = f i := ha
      choose t ht using ha'
      have hi : Function.Injective t := by
        intro i j hij
        apply (mem_filter.mp hf).2
        rw [←ht i,←ht j,hij]
      exact hout (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hi⟩,funext ht⟩)
    obtain ⟨i,hi⟩ := hx
    have hv : vertice w c f = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hw.2 _ hi,zero_mul])
    rw [hv,zero_mul]

theorem pasa (he : Function.Injective e) (hw : carga e w)
    (K : ι → ι → ℂ) (d₀ : ℂ) (q : ℕ) :
    Piernas.S w K d₀ q = Piernas.S (fun _ : η => (1:ℂ)) (fun i j => K (e i) (e j)) d₀ q := by
  simp only [Piernas.S,Piernas.V,lista he hw]

variable {s : ℕ} {U : Finset (Sit s)}

def vivo (h : ejesLibres U) :
    Lado (s-(U.image Prod.fst).card) → Lado s := Sum.map (izq U) (der h)

theorem inyectivo (h : ejesLibres U) : Function.Injective (vivo h) := by
  have h₁ : Function.Injective (izq U) := fun _ _ he =>
    (libres (U.image Prod.fst)).injective (Subtype.ext he)
  have h₂ : Function.Injective (der h) := (prolonga h).injective.comp h₁
  exact h₁.sumMap h₂

theorem fila (i : Fin s) : i ∈ Set.range (izq U) ↔ i ∉ U.image Prod.fst := by
  constructor
  · rintro ⟨j,rfl⟩
    exact mem_compl.mp ((libres (U.image Prod.fst)) j).property
  · intro hi
    obtain ⟨j,hj⟩ := (libres (U.image Prod.fst)).surjective ⟨i,mem_compl.mpr hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem columna (h : ejesLibres U) (i : Fin s) :
    i ∈ Set.range (der h) ↔ i ∉ U.image Prod.snd := by
  constructor
  · rintro ⟨j,rfl⟩ hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hi
    have hx : u.1 = izq U j := (prolonga h).injective ((prolonga_en h u hu).trans he)
    exact (fila (U:=U) _).mp ⟨j,rfl⟩ (mem_image.mpr ⟨u,hu,hx⟩)
  · intro hi
    have hf : (prolonga h).symm i ∉ U.image Prod.fst := by
      intro hm
      obtain ⟨u,hu,he⟩ := mem_image.mp hm
      apply hi
      refine mem_image.mpr ⟨u,hu,?_⟩
      rw [←prolonga_en h u hu,he,Equiv.apply_symm_apply]
    obtain ⟨j,hj⟩ := (fila _).mpr hf
    exact ⟨j,by rw [der,hj,Equiv.apply_symm_apply]⟩

theorem supervivencia (h : ejesLibres U) :
    carga (vivo h) (viva (borra U)) := by
  constructor
  · intro i
    cases i with
    | inl i =>
      change 1-eje Prod.fst (borra U) (izq U i) = 1
      rw [valor _ U h.1, if_neg ((fila _).mp ⟨i,rfl⟩)]
    | inr i =>
      change 1-eje Prod.snd (borra U) (der h i) = 1
      rw [valor _ U h.2, if_neg ((columna h _).mp ⟨i,rfl⟩)]
  · intro i hi
    cases i with
    | inl i =>
      change 1-eje Prod.fst (borra U) i = 0
      rw [valor _ U h.1]
      refine if_pos ?_
      by_contra hh
      obtain ⟨j,rfl⟩ := (fila _).mpr hh
      exact hi ⟨Sum.inl j,rfl⟩
    | inr i =>
      change 1-eje Prod.snd (borra U) i = 0
      rw [valor _ U h.2]
      apply if_pos
      by_contra hh
      obtain ⟨j,rfl⟩ := (columna h _).mpr hh
      exact hi ⟨Sum.inr j,rfl⟩

theorem restringe {b a c L C R : ℝ} (P : Fuente.Datos s b a c L C R)
    (h : ejesLibres U) (q : ℕ) (y : ℂ) :
    Fuente.pol P q (borra U) y =
      Piernas.S (fun _ : Lado (s-(U.image Prod.fst).card) => (1:ℂ))
        (fun i j => P.K (borra U) y (vivo h i) (vivo h j)) (P.det (borra U) y) q :=
  pasa (inyectivo h) (supervivencia h) _ _ _

end
end ReinasCatalogo.Bloque
