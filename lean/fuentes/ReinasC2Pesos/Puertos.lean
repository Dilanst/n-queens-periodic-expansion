import ReinasC2Restos

/-! Artículo 6, tabla de emparejamientos. Se conservan todos los
puertos y su emparejamiento. Sólo se olvida la elección de columna.
El peso se contrae en el semianillo de la lectura, antes del recorte. -/
namespace ReinasC2Pesos.Puertos
open Finset ReinasCoste
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2800

variable (D : Diagrama)

/-- Las identidades requieren una sola familia y no unen dos nudos. -/
def legal (p : Puerto) :=
  D.famP (D.par p) = D.famP p ∧ ¬(p.esNudo = true ∧ (D.par p).esNudo = true)

/-- S registra el primer puerto de cada arista de campo. El otro
puerto recibe la misma columna. -/
def elige (S : Finset Puerto) : Diagrama :=
  {D with tipo := fun p => if p ∈ S ∨ D.par p ∈ S then .campo else .identidad}

def clave : Diagrama := elige D D.primeros

def campos : Finset Puerto := D.primeros.filter (fun p => D.tipo p = .campo)

def elecciones : Finset (Finset Puerto) :=
  D.primeros.powerset.filter (fun S => (elige D S).Valido)

def catalogo : Finset Diagrama := (elecciones D).image (elige D)

theorem claveElige (S : Finset Puerto) : clave (elige D S) = clave D := rfl
theorem claveClave : clave (clave D) = clave D := rfl
theorem claveConexa : (clave D).Conexo ↔ D.Conexo := Iff.rfl
theorem clavePrimeros : (clave D).primeros = D.primeros := rfl

theorem mismaBase (E : Diagrama) (h : clave E = clave D) :
    E = {D with tipo := E.tipo} :=
  congrArg (fun d : Diagrama => {d with tipo := E.tipo}) h

theorem conexo (E : Diagrama) (h : clave E = clave D) :
    E.Conexo ↔ D.Conexo := by
  rw [← claveConexa E,← claveConexa D,h]

variable (hv : D.Valido)

include hv in
theorem orienta {p : Puerto} (hp : p ∈ D.Puertos) :
    p ∈ D.primeros ∨ D.par p ∈ D.primeros := by
  obtain ⟨hq,hpp,hne,_⟩ := v_par hv hp
  have h : (D.par p).orden ≠ p.orden := fun e => hne (orden_inj e)
  rcases lt_or_gt_of_ne h with hl|hr
  · exact Or.inr (mem_filter.mpr ⟨hq,by rw [hpp]; exact hl⟩)
  exact Or.inl (mem_filter.mpr ⟨hp,hr⟩)

include hv in
theorem unica {p : Puerto} (hp : p ∈ D.primeros) :
    D.par p ∉ D.primeros := by
  obtain ⟨hp,hlt⟩ := mem_filter.mp hp
  intro h
  have hl := (mem_filter.mp h).2
  rw [(v_par hv hp).2.1] at hl
  exact (not_lt.mpr hlt.le) hl

include hv in
theorem primaria {S : Finset Puerto} (hs : S ⊆ D.primeros) {p : Puerto}
    (hp : p ∈ D.primeros) :
    (elige D S).tipo p = if p ∈ S then .campo else .identidad := by
  have : D.par p ∉ S := fun h => unica D hv hp (hs h)
  simp [elige,this]

include hv in
theorem validaIff {S : Finset Puerto} (hs : S ⊆ D.primeros) :
    (elige D S).Valido ↔ ∀ p ∈ D.primeros, p ∉ S → legal D p := by
  constructor
  · intro h p hp hn
    have ht : (elige D S).tipo p = .identidad := by rw [primaria D hv hs hp,if_neg hn]
    exact v_ident h (show p ∈ D.Puertos from (mem_filter.mp hp).1) ht
  intro h
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hq,hpp,hne,_⟩ := v_par hv hp
    refine ⟨hq,hpp,hne,?_⟩
    simp only [elige,hpp,or_comm]
  · intro p hp
    have hf := (v_fuera hv hp).1
    have hn : p ∉ S := fun ht => hp (mem_filter.mp (hs ht)).1
    exact ⟨hf,by simp [elige,hf,hn]⟩
  intro p hp ht
  have hn : ¬ (p ∈ S ∨ D.par p ∈ S) := by
    intro h'
    simp [elige,h'] at ht
  change legal D p
  rcases orienta D hv hp with hu|hu
  · exact h p hu fun he => hn (.inl he)
  have hu' := h _ hu fun he => hn (.inr he)
  unfold legal at hu' ⊢
  rw [(v_par hv hp).2.1] at hu'
  exact ⟨hu'.1.symm,fun ⟨a,b⟩ => hu'.2 ⟨b,a⟩⟩

include hv in
theorem claveValida : (clave D).Valido :=
  (validaIff D hv (Subset.refl D.primeros)).mpr fun _ h h' => False.elim (h' h)

include hv in
theorem recupera {S : Finset Puerto} (hs : S ⊆ D.primeros) :
    campos (elige D S) = S := by
  ext p
  change (p ∈ D.primeros.filter (fun u => (elige D S).tipo u = .campo)) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hp,h⟩
    simpa [primaria D hv hs hp] using h
  intro h
  exact ⟨hs h,by rw [primaria D hv hs (hs h),if_pos h]⟩

include hv in
theorem reconstruye : elige D (campos D) = D := by
  suffices h : (elige D (campos D)).tipo = D.tipo by
    exact congrArg (fun t => {D with tipo := t}) h
  funext p
  by_cases hp : p ∈ D.Puertos
  · obtain ⟨_,_,_,he⟩ := v_par hv hp
    have h := orienta D hv hp
    cases ht : D.tipo p with
    | identidad => simp [elige,campos,he,ht]
    | campo => simp [elige,campos,he,ht,h]
  obtain ⟨hf,hi⟩ := v_fuera hv hp
  simp [elige,campos,hf,hi]

include hv in
theorem mem_catalogo (E : Diagrama) :
    E ∈ catalogo D ↔ E.Valido ∧ clave E = clave D := by
  constructor
  · intro he
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    exact ⟨(mem_filter.mp hs).2,rfl⟩
  intro he
  have heq : elige D (campos E) = E := by
    have h := congrArg (fun d => elige d (campos E)) he.2
    change elige E (campos E) = elige D (campos E) at h
    exact h.symm.trans (reconstruye E he.1)
  have hi := congrArg Diagrama.primeros he.2
  change E.primeros = D.primeros at hi
  have hs : campos E ⊆ D.primeros := hi ▸ filter_subset _ _
  exact mem_image.mpr ⟨campos E,mem_filter.mpr ⟨mem_powerset.mpr hs,
    heq.symm ▸ he.1⟩,heq⟩

variable {R : Type*} [CommSemiring R]

include hv in
theorem porEleccion (f : Diagrama → R) :
    (∑ E ∈ catalogo D, f E) = ∑ S ∈ elecciones D, f (elige D S) := by
  refine sum_image ?_
  intro S hS T hT he
  have h := congrArg campos he
  rw [recupera D hv (mem_powerset.mp (mem_filter.mp hS).1),
    recupera D hv (mem_powerset.mp (mem_filter.mp hT).1)] at h
  exact h

include hv in
theorem sumaTipos (F : Puerto → Tipo → R)
    (hF : ∀ p ∈ D.primeros, ¬ legal D p → F p .identidad = 0) :
    (∑ E ∈ catalogo D, ∏ p ∈ E.primeros, F p (E.tipo p)) =
      ∏ p ∈ D.primeros, (F p .campo + F p .identidad) := by
  rw [porEleccion D hv (fun E => ∏ p ∈ E.primeros, F p (E.tipo p)),
    Finset.prod_add (fun p => F p .campo) (fun p => F p .identidad)]
  calc
    _ = ∑ S ∈ elecciones D, (∏ p ∈ S, F p .campo) *
          ∏ p ∈ D.primeros \ S, F p .identidad := by
      apply sum_congr rfl
      intro S hs
      have hS : S ⊆ D.primeros := mem_powerset.mp (mem_filter.mp hs).1
      change (∏ p ∈ D.primeros, F p ((elige D S).tipo p)) = _
      have he : (∏ p ∈ D.primeros, F p ((elige D S).tipo p)) =
          ∏ p ∈ D.primeros, (if p ∈ S then F p .campo else F p .identidad) := by
        refine prod_congr rfl fun p hp => ?_
        rw [primaria D hv hS hp]
        split <;> rfl
      rw [he,Finset.prod_ite]
      have h₁ : D.primeros.filter (fun x => x ∈ S) = S := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr hS]
      have h₂ : D.primeros.filter (fun x => x ∉ S) = D.primeros \ S := by
        ext p
        simp
      rw [h₁,h₂]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro S hs hn
      have hS := mem_powerset.mp hs
      have hnv : ¬ (elige D S).Valido := fun h => hn (mem_filter.mpr ⟨hs,h⟩)
      rw [validaIff D hv hS] at hnv
      push_neg at hnv
      obtain ⟨p,hp,hns,hf⟩ := hnv
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hp,hns⟩) (hF p hp hf),mul_zero]

end
end ReinasC2Pesos.Puertos
