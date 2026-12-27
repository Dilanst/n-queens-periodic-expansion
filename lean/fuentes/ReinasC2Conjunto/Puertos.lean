import ReinasC2Comparacion

/-! Cambio de etiquetas entre los pares de Wick y los puertos del catálogo.
Se conservan los lazos y la marca. Fuera del soporte se usa la identidad. -/
namespace ReinasC2Conjunto.Puertos
open Finset ReinasCoste ReinasCoste.Diagrama ReinasRecorte ReinasC2Radios
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000

variable {d : ℕ} {P : Finset Puerto} (e : Fin d ≃ ↥P)

def alCatalogo (σ : Fin d → Fin d) (p : Puerto) :=
  if h : p ∈ P then (e (σ (e.symm ⟨p,h⟩))).val else p

def aWick (τ : Puerto → Puerto) (i : Fin d) :=
  if h : τ (e i).val ∈ P then e.symm ⟨τ (e i).val,h⟩ else i

theorem ida (σ : Fin d → Fin d) (i : Fin d) :
    alCatalogo e σ (e i).val = (e (σ i)).val := by
  simp [alCatalogo,(e i).property]

theorem vuelta {τ : Puerto → Puerto} (hτ : Empareja P τ) (i : Fin d) :
    τ (e i).val = (e (aWick e τ i)).val := by
  simp only [aWick,dif_pos (hτ.1 _ (e i).property).1,Equiv.apply_symm_apply]

theorem directa (σ : Fin d → Fin d) :
    aWick e (alCatalogo e σ) = σ := by
  funext i
  simp [aWick,ida,(e (σ i)).property]

theorem inversa {τ : Puerto → Puerto} (hτ : Empareja P τ) :
    alCatalogo e (aWick e τ) = τ := by
  funext p
  by_cases h : p ∈ P
  · obtain ⟨i, hi⟩ := e.surjective ⟨p,h⟩
    have ha : (e i).val = p := congrArg Subtype.val hi
    rw [← ha,ida,vuelta e hτ]
  · rw [alCatalogo,dif_neg h,hτ.2 p h]

theorem datos {σ : Fin d → Fin d} (h : σ ∈ Wick.pareos univ) (i : Fin d) :
    σ (σ i) = i ∧ σ i ≠ i :=
  ⟨((mem_filter.mp h).2 i).1,(((mem_filter.mp h).2 i).2).mpr (mem_univ _)⟩

theorem envia {σ : Fin d → Fin d} (hσ : σ ∈ Wick.pareos univ) :
    Empareja P (alCatalogo e σ) := by
  constructor
  · intro p hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p,hp⟩
    have ha : (e i).val = p := congrArg Subtype.val hi
    rw [← ha,ida,ida,(datos hσ i).1]
    exact ⟨(e (σ i)).property,rfl,fun h => (datos hσ i).2 (e.injective (Subtype.ext h))⟩
  · intro p hp
    rw [alCatalogo,dif_neg hp]

theorem recibe {τ : Puerto → Puerto} (hτ : Empareja P τ) :
    aWick e τ ∈ Wick.pareos univ := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  obtain ⟨_,hi,hne⟩ := hτ.1 _ (e i).property
  refine ⟨e.injective (Subtype.ext ?_),⟨fun _ => mem_univ _,fun _ => ?_⟩⟩
  · rw [← vuelta e hτ,← vuelta e hτ,hi]
  · intro h
    exact hne ((vuelta e hτ i).trans (congrArg (fun j => (e j).val) h))

section Conexidad
variable {D : Diagrama} (u : Fin d ≃ ↥D.Puertos) {B : Fin d → Fin d → Prop}
  (a : Fin d) (hB : ∀ p q, B p q ↔ (u p).val.vertice = (u q).val.vertice)
  {σ : Fin d → Fin d} (hσ : σ ∈ Wick.pareos univ)
  (hp : ∀ p, D.par (u p).val = (u (σ p)).val)

include hB hσ hp in
theorem conexo : Wick.cabeza B a univ σ ↔ D.Conexo := by
  constructor
  · intro h
    refine ⟨⟨_,(u a).property⟩,?_⟩
    intro T ht hex
    let Q : Fin d → Prop := fun i => (u i).val.vertice ∈ T
    have eq (i j) (hij : B i j) : Q i ↔ Q j := by
      unfold Q
      rw [(hB i j).mp hij]
    have par (i : Fin d) : Q i → Q (σ i) := by
      intro hi
      unfold Q
      rw [← hp i]
      exact ht _ (u i).property hi
    have all (i : Fin d) : Q i := by
      by_cases ha : Q a
      · have hw : univ ⊆ univ.filter Q := h _ (filter_subset _ _)
          (mem_filter.mpr ⟨mem_univ _,ha⟩)
          (fun j hj k hjk => mem_filter.mpr ⟨mem_univ _, (eq j k hjk).mp (mem_filter.mp hj).2⟩)
          (fun j hj => mem_filter.mpr ⟨mem_univ _,par j (mem_filter.mp hj).2⟩)
        exact (mem_filter.mp (hw (mem_univ i))).2
      · have hw : univ ⊆ univ.filter (fun j => ¬ Q j) := by
          apply h _ (filter_subset _ _) (mem_filter.mpr ⟨mem_univ _,ha⟩)
          · intro j hj k hjk
            exact mem_filter.mpr ⟨mem_univ _,fun hk =>
              (mem_filter.mp hj).2 ((eq j k hjk).mpr hk)⟩
          · intro j hj
            refine mem_filter.mpr ⟨mem_univ _,fun hk => (mem_filter.mp hj).2 ?_⟩
            simpa only [(datos hσ j).1] using par (σ j) hk
        obtain ⟨q,hq,hqt⟩ := hex
        obtain ⟨j,hj⟩ := u.surjective ⟨q,hq⟩
        exfalso
        apply (mem_filter.mp (hw (mem_univ j))).2
        unfold Q
        rw [hj]
        exact hqt
    intro q hq
    obtain ⟨i,hi⟩ := u.surjective ⟨q,hq⟩
    have hx := all i
    unfold Q at hx
    rw [hi] at hx
    exact hx
  · intro h t _ ha he hs
    let T : Set Vertice := {v | ∃ i ∈ t, (u i).val.vertice = v}
    have ht : ∀ q ∈ D.Puertos, q.vertice ∈ T → (D.par q).vertice ∈ T := by
      intro q hq hqt
      obtain ⟨i,hi,heq⟩ := hqt
      obtain ⟨j,hj⟩ := u.surjective ⟨q,hq⟩
      have hqj : (u j).val = q := congrArg Subtype.val hj
      rw [← hqj] at heq ⊢
      have hjt := he i hi j ((hB i j).mpr heq)
      exact ⟨σ j, hs j hjt, by rw [hp]⟩
    intro j _
    obtain ⟨i,hi,hij⟩ := h.2 T ht ⟨_,(u a).property,a,ha,rfl⟩ _ (u j).property
    exact he i hi j ((hB i j).mpr hij)

end Conexidad
end
end ReinasC2Conjunto.Puertos
