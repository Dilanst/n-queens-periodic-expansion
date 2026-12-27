import ReinasExtraccion

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion
noncomputable section
open scoped Classical
set_option maxHeartbeats 3300000

variable {U Y : Atomos} {L R C D : Finset ℕ} {s t : ℕ} {w : Finset ℕ → ℂ → ℂ}

/-- En el catálogo extendido hay todas las torres, incluidas las que se
anulan en el extremo físico. Las dos listas se dan sin orden. -/
structure FondoAxial (U : Atomos) (L R C : Finset ℕ) (s : ℕ) : Prop where
  filas : R ⊆ L
  cols : C ⊆ L
  separa : Disjoint R C
  nr : R.card = s
  nc : C.card = s
  pares : ∀ i ∈ R, ∀ j ∈ C, ({i,j} : Finset ℕ) ∈ U
  vac : ∀ v ∈ L, v ∉ R → v ∉ C → ({v} : Finset ℕ) ∈ U
  ejes : ∀ e ∈ fibrasFila U L, (e ∩ R).card = (e ∩ C).card ∧ (e ∩ R).card ≤ 1

def cuentaFila (R : Finset ℕ) (Y : Atomos) := ∑ e ∈ Y, (e ∩ R).card

def Seleccion (U : Atomos) (L : Finset ℕ) (Y : Atomos) : Prop :=
  Y ⊆ fibrasFila U L ∧ (Y : Set (Finset ℕ)).PairwiseDisjoint id

def parOrigen (R C : Finset ℕ) (e : Finset ℕ) :=
  ∃ i ∈ R, ∃ j ∈ C, e = {i,j}

def vacOrigen (R C : Finset ℕ) (e : Finset ℕ) :=
  ∃ v, v ∉ R ∧ v ∉ C ∧ e = {v}

def precioOrigen (R C : Finset ℕ) (s : ℕ) (e : Finset ℕ) : ℝ :=
  if parOrigen R C e then (s:ℝ)⁻¹ else if vacOrigen R C e then 1 else 0

def OrigenPlano (U : Atomos) (L R C : Finset ℕ) (s : ℕ)
    (w : Finset ℕ → ℂ → ℂ) : Prop :=
  ∀ e ∈ fibrasFila U L, w e 0 = (precioOrigen R C s e : ℂ)

theorem seleccionCabe (h : cabe U L Y) : Seleccion U L Y := by
  obtain ⟨X,hX,hy⟩ := h
  obtain ⟨hs,hu⟩ := enFamilia.mp hX
  refine ⟨hy.trans hs,?_⟩
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  exact hab ((hu k ((mem_filter.mp (hs (hy ha))).2 hk)).unique ⟨hy ha,hk⟩ ⟨hy hb,hk'⟩)

theorem cuentaSeleccion (h : Seleccion U L Y) (R : Finset ℕ) :
    cuentaFila R Y = (Y.biUnion id ∩ R).card := by
  rw [biUnion_inter]
  symm
  apply card_biUnion
  intro a ha b hb hab
  exact (h.2 ha hb hab).mono inter_subset_left inter_subset_left

theorem cuentaLibre (h : Seleccion U L Y) (hr : R ⊆ L) :
    (R ∩ libre L Y).card + cuentaFila R Y = R.card := by
  have he : R ∩ libre L Y = R \ Y.biUnion id := by
    ext i
    simp only [libre,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,hr p.1,p.2⟩⟩
  rw [he,cuentaSeleccion h,inter_comm,card_sdiff_add_card_inter]

theorem cuentaPar (H : FondoAxial U L R C s) (h : Seleccion U L Y) :
    cuentaFila R Y = cuentaFila C Y ∧ cuentaFila R Y ≤ Y.card := by
  constructor
  · exact sum_congr rfl fun e he => (H.ejes e (h.1 he)).1
  · exact (sum_le_sum (fun e he => (H.ejes e (h.1 he)).2)).trans_eq (by simp)

theorem ejesSobreSeleccion (H : FondoAxial U L R C s) (h : Seleccion U L Y) :
    (R ∩ libre L Y).card = s-cuentaFila R Y ∧
    (C ∩ libre L Y).card = s-cuentaFila R Y ∧ cuentaFila R Y ≤ s := by
  have hr := cuentaLibre h H.filas
  have hc := cuentaLibre h H.cols
  rw [H.nr] at hr
  rw [H.nc,← (cuentaPar H h).1] at hc
  omega

theorem precioNoCero {e : Finset ℕ} (he : precioOrigen R C s e ≠ 0) :
    parOrigen R C e ∨ vacOrigen R C e := by
  by_cases hp : parOrigen R C e
  · exact Or.inl hp
  · exact Or.inr (by by_contra hv; simp [precioOrigen,hp,hv] at he)

theorem enumeraLinea {S : Finset ℕ} (h : S.card = t) :
    ∃ a : Fin t → ℕ, Function.Injective a ∧ ∀ k, k ∈ S ↔ ∃ i, k = a i := by
  subst t
  refine ⟨ReinasTrayecto.enumera S,ReinasTrayecto.enum_iny S,fun k => ?_⟩
  have hs : k ∈ univ.image (ReinasTrayecto.enumera S) ↔ k ∈ S := by
    rw [ReinasTrayecto.enum_im]
  simpa [eq_comm] using hs.symm

/-- Se conserva el denominador s del fondo, aunque sólo sobrevivan t
índices de cada eje. La admisibilidad vale para toda permutación. -/
theorem planoInterior (H : FondoAxial U L R C s) (hd : D ⊆ L)
    (hR : (R ∩ D).card = t) (hC : (C ∩ D).card = t) :
    ∃ P : PlanoTorres t U D (precioOrigen R C s),
      (∀ σ, P.admite σ) ∧ (∀ i j, P.entrada i j = (s:ℝ)⁻¹) ∧
      (∀ a ∈ P.V, precioOrigen R C s {a} = 1) := by
  obtain ⟨r,hr,er⟩ := enumeraLinea hR
  obtain ⟨c,hc,ec⟩ := enumeraLinea hC
  have rr (i) := mem_inter.mp ((er (r i)).mpr ⟨i,rfl⟩)
  have cc (j) := mem_inter.mp ((ec (c j)).mpr ⟨j,rfl⟩)
  have hn (i) (k) (hk : k ∈ C) : r i ≠ k :=
    fun he => disjoint_left.mp H.separa (rr i).1 (he.symm ▸ hk)
  let V := D \ (R ∪ C)
  have hv (v) (h : v ∈ V) : v ∈ D ∧ v ∉ R ∧ v ∉ C := by
    simpa [V] using h
  have ha (i j) : ({r i,c j} : Finset ℕ) ∈ fibrasFila U D := by
    apply mem_filter.mpr
    exact ⟨H.pares _ (rr i).1 _ (cc j).1, insert_subset (rr i).2
      (singleton_subset_iff.mpr (cc j).2)⟩
  let P : PlanoTorres t U D (precioOrigen R C s) := {
    fila := r
    col := c
    V := V
    hf := hr
    hc := hc
    hfc := fun i j => hn i _ (cc j).1
    hfv := fun i h => (hv _ h).2.1 (rr i).1
    hcv := fun j h => (hv _ h).2.2 (cc j).1
    particion := by
      intro k
      rw [← er,← ec]
      simp only [V,mem_sdiff,mem_union,mem_inter]
      tauto
    vacantes := by
      intro v h
      obtain ⟨hv,hn,hc⟩ := hv v h
      exact mem_filter.mpr ⟨H.vac v (hd hv) hn hc,singleton_subset_iff.mpr hv⟩
    noVacio := by
      intro e _ he
      rcases precioNoCero he with ⟨a,_,b,_,rfl⟩ | ⟨v,_,_,rfl⟩
      · exact ⟨_,mem_insert_self _ _⟩
      · exact ⟨_,mem_singleton_self _⟩
    enFila := by
      intro e he hw i hi
      have he' := (mem_filter.mp he).2
      rcases precioNoCero hw with ⟨a,_,b,hb,rfl⟩ | ⟨v,hnv,_,rfl⟩
      · have h₁ := (mem_insert.mp hi).resolve_right
          (fun h => hn i b hb (mem_singleton.mp h))
        have h₂ : b ∈ D := he' (mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨j,hj⟩ := (ec b).mp (mem_inter.mpr ⟨hb,h₂⟩)
        exact ⟨j,by rw [h₁,hj]⟩
      · exact (hnv ((mem_singleton.mp hi) ▸ (rr i).1)).elim
    enV := by
      intro e _ hw k hk he
      rcases precioNoCero hw with ⟨a,ha,b,hb,rfl⟩ | ⟨v,_,_,rfl⟩
      · rcases mem_insert.mp he with rfl|h
        · exact ((hv _ hk).2.1 ha).elim
        · exact ((hv _ hk).2.2 ((mem_singleton.mp h).symm ▸ hb)).elim
      · rw [mem_singleton.mp he] }
  refine ⟨P,fun σ i => ha i (σ i),?_,?_⟩
  · intro i j
    have hp : parOrigen R C {r i,c j} := ⟨_,(rr i).1,_,(cc j).1,rfl⟩
    change (if ({r i,c j} : Finset ℕ) ∈ fibrasFila U D then precioOrigen R C s {r i,c j}
      else 0) = _
    rw [if_pos (ha i j),precioOrigen,if_pos hp]
  · intro a h
    have hv' := hv a h
    have hp : ¬ parOrigen R C {a} := by
      rintro ⟨u,hu,v,_,he⟩
      have hh : u ∈ ({a} : Finset ℕ) := he.symm ▸ mem_insert_self _ _
      exact hv'.2.1 ((mem_singleton.mp hh) ▸ hu)
    have hh : vacOrigen R C {a} := ⟨a,hv'.2.1,hv'.2.2,rfl⟩
    rw [precioOrigen,if_neg hp,if_pos hh]

theorem planos (H : FondoAxial U L R C s) (hw : OrigenPlano U L R C s w) (N : ℕ) :
    Planos U L w (cuentaFila R) s N := by
  refine ⟨?_,fun _ hy => (cuentaPar H (seleccionCabe hy)).2,?_⟩
  · obtain ⟨P,_,hp,hv⟩ := planoInterior H (Subset.refl L)
      (by rw [inter_eq_left.mpr H.filas,H.nr,Nat.sub_zero] : (R ∩ L).card = s-0)
      (by rw [inter_eq_left.mpr H.cols,H.nc,Nat.sub_zero])
    exact ⟨_,P,hw,hp,hv⟩
  · intro Y hy _
    have h := ejesSobreSeleccion H (seleccionCabe hy)
    obtain ⟨P,_,hp,hv⟩ := planoInterior H (show libre L Y ⊆ L from sdiff_subset) h.1 h.2.1
    exact ⟨_,P,fun e he => hw e (mem_filter.mpr ⟨(mem_filter.mp he).1,
      (mem_filter.mp he).2.trans sdiff_subset⟩),hp,hv⟩

end
end ReinasCorrespondencia
