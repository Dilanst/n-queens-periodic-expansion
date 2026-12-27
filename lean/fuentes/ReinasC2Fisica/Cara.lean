import ReinasC2Mixtas

/-! Artículo 6, filas activas. La máscara lleva los índices originales de
filas y columnas. Sólo las casillas de filas de Y consumen diagonales.
Cada diagonal restante se cubre una sola vez con su vacante. -/
namespace ReinasC2Fisica.Cara
open Finset ReinasInserta ReinasEmpareja
open ReinasMascara (cuatro tipoComun)
open ReinasEnergia (idD idA)
open ReinasTrayecto (filasOriginales colOriginal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2500

variable {n s : ℕ} {R G : Fin s → Fin n} {Y : Finset (Fin s)}
    {A : Finset (Fin s × Fin s)}

def celda (R G : Fin s → Fin n) (Y : Finset (Fin s)) (i j : Fin s) : Finset ℕ :=
  if i ∈ Y then cuatro (R i) (G j) else {(R i).val,n+(G j).val}

def oblicuas (n : ℕ) := Ico (2*n) (6*n : ℕ)

def lineas (R G : Fin s → Fin n) :=
  (univ.image fun i => (R i).val) ∪
  ((univ.image fun j => n+(G j).val) ∪ oblicuas n)

def atomos (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) :=
  (A.image fun x => celda R G Y x.1 x.2) ∪ ((oblicuas n).image fun k => ({k} : Finset ℕ))

theorem ejes (k : ℕ) : k ∈ lineas R G ↔
    (∃ i, (R i).val = k) ∨ (∃ j, n+(G j).val = k) ∨ k ∈ oblicuas n := by
  simp [lineas]

theorem enAtomo (e : Finset ℕ) : e ∈ atomos R G A Y ↔
    (∃ i j, (i,j) ∈ A ∧ celda R G Y i j = e) ∨ ∃ k ∈ oblicuas n, {k} = e := by
  simp [atomos,Prod.exists]

theorem tipos (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) :
    Tipos (Y.image R) (atomos R G A Y) (fun _ => 1) (lineas R G) := by
  constructor
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact (ejes _).mpr (.inl ⟨i,rfl⟩)
  intro e he
  refine ⟨zero_le_one,fun _ => ?_⟩
  rcases (enAtomo _).mp (mem_filter.mp he).1 with ⟨i,j,_,rfl⟩|⟨k,hk,rfl⟩
  · by_cases hi : i ∈ Y
    · exact .inr (.inr ⟨R i,mem_image_of_mem R hi,G j,if_pos hi⟩)
    · exact .inr (.inl ⟨R i,G j,if_neg hi⟩)
  · have h := (mem_Ico.mp hk).1
    exact .inl ⟨k,by omega,rfl⟩

theorem fila (hR : Function.Injective R) (k i j : Fin s) :
    (R k).val ∈ celda R G Y i j ↔ k = i := by
  unfold celda
  split
  · rw [filasOriginales,hR.eq_iff]
  · simp only [mem_insert,mem_singleton,show (R k).val ≠ n + (G j).val by omega,
      or_false,← Fin.ext_iff,hR.eq_iff]

theorem columna (hG : Function.Injective G) (k i j : Fin s) :
    n+(G k).val ∈ celda R G Y i j ↔ k = j := by
  unfold celda
  split
  · rw [colOriginal,hG.eq_iff]
  · simp only [mem_insert,mem_singleton,show n + (G k).val ≠ (R i).val by omega,
      false_or,Nat.add_left_cancel_iff,← Fin.ext_iff,hG.eq_iff]

theorem situada (i j : Fin s) : celda R G Y i j ⊆ lineas R G := by
  intro k hk
  apply (ejes k).mpr
  have ht : k ∈ cuatro (R i) (G j) := by
    unfold celda at hk
    split at hk
    · exact hk
    · simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl <;> simp [cuatro]
  simp only [cuatro,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inl ⟨j,rfl⟩)
  · exact .inr (.inr (mem_Ico.mpr (by omega)))
  · exact .inr (.inr (mem_Ico.mpr (by omega)))

variable {σ : Equiv.Perm (Fin s)}

theorem separa (hR : Function.Injective R) (hG : Function.Injective G)
    (hp : Campo.parcial A (Precios.original R G) Y σ)
    {i j : Fin s} (hne : i ≠ j) :
    Disjoint (celda R G Y i (σ i)) (celda R G Y j (σ j)) := by
  rw [disjoint_left]
  intro k hi hj
  have ofFila (h : i ∉ Y) : False := by
    simp only [celda,if_neg h,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hne ((fila hR _ _ _).mp hj)
    · exact hne (σ.injective ((columna hG _ _ _).mp hj))
  have ofCol (h : j ∉ Y) : False := by
    simp only [celda,if_neg h,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hne ((fila hR _ _ _).mp hi).symm
    · exact hne (σ.injective ((columna hG _ _ _).mp hi)).symm
  have hy := Classical.byContradiction ofFila
  have hz := Classical.byContradiction ofCol
  rw [celda,if_pos hy] at hi
  rw [celda,if_pos hz] at hj
  rcases tipoComun (mem_inter.mpr ⟨hi,hj⟩) with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact hne (hR (Fin.ext h))
  · exact hne (σ.injective (hG (Fin.ext h)))
  · apply hp.2 i hy j hz hne
    refine ⟨fun e => hne (congrArg Prod.fst e),Or.inl ?_⟩
    change (R i).val + (G (σ j)).val = (R j).val + (G (σ i)).val
    simp only [idD] at h
    omega
  · apply hp.2 i hy j hz hne
    refine ⟨fun e => hne (congrArg Prod.fst e),Or.inr ?_⟩
    change (R i).val + (G (σ i)).val = (R j).val + (G (σ j)).val
    simp only [idA] at h
    omega

def cub (R G : Fin s → Fin n) (Y : Finset (Fin s)) (σ : Equiv.Perm (Fin s)) :=
  (univ.image fun i => celda R G Y i (σ i)) ∪
    (((oblicuas n).filter fun k => ∀ i, k ∉ celda R G Y i (σ i)).image
      fun k => ({k} : Finset ℕ))

theorem enCub (e : Finset ℕ) : e ∈ cub R G Y σ ↔
    (∃ i, celda R G Y i (σ i) = e) ∨
    ∃ k, (k ∈ oblicuas n ∧ ∀ i, k ∉ celda R G Y i (σ i)) ∧ {k} = e := by
  simp only [cub,mem_union,mem_image,mem_univ,true_and,mem_filter]

theorem singular {e : Finset ℕ} (he : e ∈ cub R G Y σ)
    {i : Fin s} (hi : (R i).val ∈ e) (hR : Function.Injective R) :
    e = celda R G Y i (σ i) := by
  rcases (enCub _).mp he with ⟨j,rfl⟩|⟨k,⟨hk,_⟩,rfl⟩
  · obtain rfl := (fila hR _ _ _).mp hi
    rfl
  · have := (mem_Ico.mp hk).1
    rw [mem_singleton] at hi
    omega

theorem inyectiva (hR : Function.Injective R) (hG : Function.Injective G) :
    Function.Injective (cub R G Y) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  have h : celda R G Y i (σ i) ∈ cub R G Y τ := by
    rw [← he]
    exact (enCub _).mpr (.inl ⟨i,rfl⟩)
  have hc := singular h ((fila hR i _ _).mpr rfl) hR
  apply (columna (R:=R) (Y:=Y) hG (σ i) i (τ i)).mp
  rw [← hc]
  exact (columna hG _ _ _).mpr rfl

theorem valida (hR : Function.Injective R) (hG : Function.Injective G)
    (hp : Campo.parcial A (Precios.original R G) Y σ) :
    cub R G Y σ ∈ familiaFila (atomos R G A Y) (lineas R G) := by
  refine enFamilia.mpr ⟨?_,?_⟩
  · intro e he
    apply mem_filter.mpr
    rcases (enCub _).mp he with ⟨i,rfl⟩|⟨k,⟨hk,_⟩,rfl⟩
    · exact ⟨(enAtomo _).mpr (.inl ⟨i,σ i,hp.1 i,rfl⟩),situada _ _⟩
    · exact ⟨(enAtomo _).mpr (.inr ⟨k,hk,rfl⟩),singleton_subset_iff.mpr
        ((ejes k).mpr (.inr (.inr hk)))⟩
  intro k hk
  by_cases h : ∃ i, k ∈ celda R G Y i (σ i)
  · obtain ⟨i,hi⟩ := h
    refine ⟨_,⟨(enCub _).mpr (.inl ⟨i,rfl⟩),hi⟩,?_⟩
    rintro e ⟨he,hk'⟩
    rcases (enCub _).mp he with ⟨j,rfl⟩|⟨l,⟨_,hl⟩,rfl⟩
    · have eq : i = j := by
        by_contra hne
        exact disjoint_left.mp (separa hR hG hp hne) hi hk'
      subst j
      rfl
    · rw [mem_singleton] at hk'
      exact (hl i (hk' ▸ hi)).elim
  · rcases (ejes _).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩|hv
    · exact (h ⟨i,(fila hR _ _ _).mpr rfl⟩).elim
    · exact (h ⟨σ.symm j,(columna hG _ _ _).mpr (σ.apply_symm_apply j).symm⟩).elim
    have hh : ∀ i, k ∉ celda R G Y i (σ i) := fun i hi => h ⟨i,hi⟩
    refine ⟨{k},⟨(enCub _).mpr (.inr ⟨k,⟨hv,hh⟩,rfl⟩),mem_singleton_self _⟩,?_⟩
    rintro e ⟨he,hk'⟩
    rcases (enCub _).mp he with ⟨j,rfl⟩|⟨l,_,rfl⟩
    · exact (hh j hk').elim
    · rw [mem_singleton] at hk'
      rw [hk']

theorem recupera (hR : Function.Injective R) (hG : Function.Injective G)
    {X : Finset (Finset ℕ)} (hx : X ∈ familiaFila (atomos R G A Y) (lineas R G)) :
    ∃ σ, Campo.parcial A (Precios.original R G) Y σ ∧ cub R G Y σ = X := by
  obtain ⟨hs,hu⟩ := enFamilia.mp hx
  have hf (i : Fin s) : ∃ j, (i,j) ∈ A ∧ celda R G Y i j ∈ X := by
    obtain ⟨e,⟨he,hi⟩,_⟩ := hu _ ((ejes _).mpr (.inl ⟨i,rfl⟩))
    rcases (enAtomo _).mp (mem_filter.mp (hs he)).1 with ⟨a,b,hb,rfl⟩|⟨k,hk,rfl⟩
    · obtain rfl := (fila hR _ _ _).mp hi
      exact ⟨b,hb,he⟩
    · have := (mem_Ico.mp hk).1
      rw [mem_singleton] at hi
      omega
  choose f hf using hf
  have hin : Function.Injective f := by
    intro i j hij
    have hc : n+(G (f i)).val ∈ lineas R G := (ejes _).mpr (.inr (.inl ⟨f i,rfl⟩))
    have he := (hu _ hc).unique ⟨(hf i).2,(columna hG _ _ _).mpr rfl⟩
      ⟨(hf j).2,(columna hG _ _ _).mpr hij⟩
    apply (fila (Y:=Y) (G:=G) hR i j (f j)).mp
    rw [← he]
    exact (fila hR _ _ _).mpr rfl
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)
  have ht (i : Fin s) : celda R G Y i (τ i) ∈ X := (hf i).2
  have hp : Campo.parcial A (Precios.original R G) Y τ := by
    refine ⟨fun i => (hf i).1,?_⟩
    intro i hi j hj hne h
    have hd : Disjoint (celda R G Y i (τ i)) (celda R G Y j (τ j)) := by
      rw [disjoint_left]
      intro k hk hk'
      have he := (hu k (situada _ _ hk)).unique ⟨ht i,hk⟩ ⟨ht j,hk'⟩
      apply hne
      apply (fila (Y:=Y) (G:=G) hR i j (τ j)).mp
      rw [← he]
      exact (fila hR _ _ _).mpr rfl
    rw [celda,if_pos hi,celda,if_pos hj] at hd
    exact (ReinasTasas.sinAtaqueCelda hd).2 ((Precios.porDistancia _ _ _ _).mp h).2
  have hsub : X ⊆ cub R G Y τ := by
    intro e he
    rcases (enAtomo _).mp (mem_filter.mp (hs he)).1 with ⟨i,j,_,rfl⟩|⟨k,hk,rfl⟩
    · have hc : (R i).val ∈ lineas R G := (ejes _).mpr (.inl ⟨i,rfl⟩)
      exact (enCub _).mpr (.inl ⟨i,(hu _ hc).unique
        ⟨ht i,(fila hR _ _ _).mpr rfl⟩ ⟨he,(fila hR _ _ _).mpr rfl⟩⟩)
    · refine (enCub _).mpr (.inr ⟨k,⟨hk,?_⟩,rfl⟩)
      intro i hi
      have hc : k ∈ lineas R G := (ejes _).mpr (.inr (.inr hk))
      have heq := (hu _ hc).unique ⟨ht i,hi⟩ ⟨he,mem_singleton_self k⟩
      have hri : (R i).val ∈ celda R G Y i (τ i) := (fila hR _ _ _).mpr rfl
      rw [heq,mem_singleton] at hri
      have := (mem_Ico.mp hk).1
      omega
  refine ⟨τ,hp,Subset.antisymm ?_ hsub⟩
  intro e he
  rcases (enCub _).mp he with ⟨i,rfl⟩|⟨k,⟨hk,_⟩,rfl⟩
  · exact ht i
  · have hc : k ∈ lineas R G := (ejes _).mpr (.inr (.inr hk))
    obtain ⟨b,⟨hb,hk'⟩,_⟩ := hu _ hc
    have heq := ((enFamilia.mp (valida hR hG hp)).2 _ hc).unique
      ⟨hsub hb,hk'⟩ ⟨he,mem_singleton_self k⟩
    rw [← heq]
    exact hb

theorem masa (hR : Function.Injective R) (hG : Function.Injective G)
    (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) :
    masaActiva (atomos R G A Y) (fun _ => 1) (lineas R G) =
      Campo.masa A (Precios.original R G) Y := by
  have he : familiaFila (atomos R G A Y) (lineas R G) =
      (univ.filter (Campo.parcial A (Precios.original R G) Y)).image (cub R G Y) := by
    ext X
    constructor
    · intro hx
      obtain ⟨σ,hp,rfl⟩ := recupera hR hG hx
      exact mem_image.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
    · intro hx
      obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
      exact valida hR hG (mem_filter.mp hσ).2
  simp [masaActiva,Zfila,he,card_image_of_injective _ (inyectiva hR hG),Campo.masa]

/-- Tras cada revelación, la rama de una fila activa sólo usa casillas
de cuatro líneas enteras que aún caben en D. -/
theorem ramaActiva (hR : Function.Injective R) (A : Finset (Fin s × Fin s))
    (Y : Finset (Fin s)) (D : Finset ℕ) {i : Fin s} (hi : i ∈ Y) :
    ramaFila (atomos R G A Y) D (R i).val =
      ((univ.filter fun j => (i,j) ∈ A ∧ cuatro (R i) (G j) ⊆ D).image
        fun j => cuatro (R i) (G j)) := by
  ext e
  rw [ramaFila,mem_filter,fibrasFila,mem_filter,enAtomo]
  constructor
  · rintro ⟨⟨he,hd⟩,hr⟩
    rcases he with ⟨a,b,hb,rfl⟩|⟨k,hk,rfl⟩
    · have ha := (fila hR _ _ _).mp hr
      subst a
      rw [celda,if_pos hi] at hd ⊢
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,hd⟩,rfl⟩
    · have := (mem_Ico.mp hk).1
      rw [mem_singleton] at hr
      omega
  · intro he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hd⟩ := (mem_filter.mp hj).2
    exact ⟨⟨.inl ⟨i,j,ha,by rw [celda,if_pos hi]⟩,hd⟩,
      (filasOriginales _ _ _).mpr rfl⟩

end
end ReinasC2Fisica.Cara
