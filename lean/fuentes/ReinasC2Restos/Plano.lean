import ReinasC2Fisica

/-! Artículo 6, caras físicas. El mismo conjunto de prescripciones determina
las líneas supervivientes de la hoja y los dos índices del menor equilibrado. -/
namespace ReinasC2Restos.Plano
open Finset ReinasInserta ReinasExtraccion ReinasC2Fisica.Cara
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasDiscos.Ancla (Clase)
open ReinasMascara (cuatro)
open ReinasTrayecto (filasOriginales colOriginal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2400

variable {n s : ℕ} {R G : Fin s → Fin n} {Y : Finset (Fin s)}
    {A U : Finset (Sit s)} {L : Finset ℕ} {T : Finset (Fin n)}

/-- Se recuperan sitios prescritos REALES, sin completar el tablero. -/
theorem prescritos (hR : Function.Injective R) (hG : Function.Injective G)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L T) :
    ∃ U ⊆ A, ejesLibres U ∧ U.image Prod.fst ⊆ Y ∧
      (∀ i, (R i).val ∈ L ↔ i ∉ U.image Prod.fst) ∧
      (∀ j, n+(G j).val ∈ L ↔ j ∉ U.image Prod.snd) := by
  induction ht with
  | inicio =>
    refine ⟨∅,empty_subset _,by simp [ejesLibres],by simp,?_,?_⟩
    · intro i
      exact iff_of_true ((ejes _).mpr (.inl ⟨i,rfl⟩)) (by simp)
    intro j
    exact iff_of_true ((ejes _).mpr (.inr (.inl ⟨j,rfl⟩))) (by simp)
  | @hijo D T j e h hj he _ ih =>
    obtain ⟨U,hA,hu,hY,hf,hc⟩ := ih
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ((conservaFilas (tipos R G A Y) h).2.1 hj)
    rw [ramaActiva hR A Y D hk] at he
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hd⟩ := (mem_filter.mp hl).2
    have hk' := (hf k).mp (hd ((filasOriginales _ _ _).mpr rfl))
    have hl' := (hc l).mp (hd ((colOriginal _ _ _).mpr rfl))
    have hm : (k,l) ∉ (↑U : Set (Sit s)) := fun h => hk' (mem_image_of_mem Prod.fst h)
    refine ⟨insert (k,l) U,insert_subset ha hA,?_,?_,?_,?_⟩
    · simp only [ejesLibres,coe_insert,Set.injOn_insert hm,← Finset.coe_image,Finset.mem_coe]
      exact ⟨⟨hu.1,hk'⟩,hu.2,hl'⟩
    · rw [image_insert]
      exact insert_subset hk hY
    · intro i
      rw [mem_sdiff,hf,filasOriginales,hR.eq_iff,image_insert,mem_insert]
      exact and_comm.trans not_or.symm
    intro i
    rw [mem_sdiff,hc,colOriginal,hG.eq_iff,image_insert,mem_insert]
    exact and_comm.trans not_or.symm

theorem plano (hR : Function.Injective R) (hG : Function.Injective G)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L ∅) :
    ∃ U ⊆ A, U.image Prod.fst = Y ∧ ∃ hu : ejesLibres U,
    ∃ H : PlanoTorres (s-(U.image Prod.fst).card) (atomos R G A Y) L (fun _ => 1),
    ∀ i j, H.entrada i j = if (izq U i,der hu j) ∈ A then (1:ℝ) else 0 := by
  obtain ⟨U,hA,hu,hY,hf,hc⟩ := prescritos hR hG ht
  have hh := tipos R G A Y
  have hL := conservaFilas hh ht
  have hy : U.image Prod.fst = Y := by
    refine Subset.antisymm hY ?_
    intro i hi
    by_contra hout
    have hm := (hL.2.2 (R i) (mem_image_of_mem R hi)).mpr ((hf i).mpr hout)
    simp at hm
  have hf' (i) : (R i).val ∈ L ↔ i ∈ Set.range (izq U) :=
    (hf i).trans (ReinasCatalogo.Bloque.fila i).symm
  have hc' (j) : n+(G j).val ∈ L ↔ j ∈ Set.range (der hu) :=
    (hc j).trans (ReinasCatalogo.Bloque.columna hu j).symm
  have hi : Function.Injective (izq U) := fun _ _ he =>
    (libres (U.image Prod.fst)).injective (Subtype.ext he)
  have hj : Function.Injective (der hu) := (prolonga hu).injective.comp hi
  have hr (k) (hk : k < n) : k ∈ L ↔ ∃ i, k = (R (izq U i)).val := by
    constructor
    · intro h
      rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|hv
      · obtain ⟨x,rfl⟩ := (hf' i).mp h
        exact ⟨x,rfl⟩
      · omega
      have := (mem_Ico.mp hv).1
      omega
    rintro ⟨i,rfl⟩
    exact (hf' _).mpr ⟨i,rfl⟩
  have hg (k) (hl : n ≤ k) (hk : k < 2*n) : k ∈ L ↔ ∃ j, k = n+(G (der hu j)).val := by
    constructor
    · intro h
      rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|hv
      · omega
      · obtain ⟨x,rfl⟩ := (hc' j).mp h
        exact ⟨x,rfl⟩
      have := (mem_Ico.mp hv).1
      omega
    rintro ⟨j,rfl⟩
    exact (hc' _).mpr ⟨j,rfl⟩
  have hv (v) (h : v ∈ L) (hv : 2*n ≤ v) :
      {v} ∈ fibrasFila (atomos R G A Y) L := by
    refine mem_filter.mpr ⟨(enAtomo _).mpr (.inr ⟨v,?_,rfl⟩),singleton_subset_iff.mpr h⟩
    rcases (ejes _).mp (hL.1 h) with ⟨i,rfl⟩|⟨j,rfl⟩|h'
    · omega
    · omega
    exact h'
  let H := planoAlcanzado hh ht (vaciaDeTorres hh ht) (R ∘ izq U) (G ∘ der hu)
    (hR.comp hi) (hG.comp hj) hr hg hv
  refine ⟨U,hA,hy,hu,H,?_⟩
  intro i j
  have hiY : izq U i ∉ Y := by
    rw [← hy]
    exact (hf _).mp ((hf' _).mpr ⟨i,rfl⟩)
  have he : H.par i j = celda R G Y (izq U i) (der hu j) := (if_neg hiY).symm
  have he' : H.par i j ∈ fibrasFila (atomos R G A Y) L ↔ (izq U i,der hu j) ∈ A := by
    rw [he]
    constructor
    · intro h
      rcases (enAtomo _).mp (mem_filter.mp h).1 with ⟨a,b,hab,heq⟩|⟨v,hv,heq⟩
      · have h₁ : izq U i = a := (fila hR _ _ _).mp (heq.symm ▸ (fila hR _ _ _).mpr rfl)
        have h₂ : der hu j = b := (columna hG _ _ _).mp (heq.symm ▸ (columna hG _ _ _).mpr rfl)
        rwa [h₁,h₂]
      have hmem : (R (izq U i)).val ∈ ({v} : Finset ℕ) := by
        rw [heq]
        exact (fila hR _ _ _).mpr rfl
      have := (mem_Ico.mp hv).1
      rw [mem_singleton] at hmem
      omega
    intro h
    refine mem_filter.mpr ⟨(enAtomo _).mpr (.inl ⟨_,_,h,rfl⟩),?_⟩
    rw [celda,if_neg hiY]
    exact insert_subset ((hf' _).mpr ⟨i,rfl⟩) (singleton_subset_iff.mpr ((hc' _).mpr ⟨j,rfl⟩))
  rw [PlanoTorres.entrada,if_congr he' rfl rfl]

variable {C σ c δ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}

theorem equilibra (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hr : Radios C (1-σ) c δ) (hy : (Y.card:ℝ) < c*s)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) L ∅) :
    ∃ (H : PlanoTorres (s-Y.card) (atomos R G A Y) L (fun _ => 1))
      (D : Fin (s-Y.card) → Fin (s-Y.card) → ℝ) (f g : Fin (s-Y.card) → ℝ) (q : ℝ),
      Clase D (2*C) (1-(1-σ)/2) ∧ (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
      (∀ i j, H.entrada i j = f i * g j * D i j) ∧
      (∏ _v ∈ H.V, (1:ℝ)) * ((∏ i, f i) * ∏ j, g j) = Real.exp q := by
  obtain ⟨U,hA,hY,hu,H,hh⟩ := plano hR hG ht
  subst Y
  rw [card_image_of_injOn hu.1] at hy
  have hM := deClase he hσ
  obtain ⟨a,b,hab⟩ := construccion hM hr
  have hd := Brecha.escala hM hr hab hu hy
  obtain ⟨hf,hg⟩ := hab.balance U hu hy
  have hs := (Vivos.corto hr.c1 le_rfl hy).1
  have hs' : 0 < (s:ℝ) := by exact_mod_cast he.1.tam
  have hk : 0 < ((s-(U.image Prod.fst).card:ℕ):ℝ) := by
    exact_mod_cast (show 0 < s-(U.image Prod.fst).card by rw [vivos hu]; omega)
  let f := fun i => |u (izq U i)| * (((s-(U.image Prod.fst).card:ℕ):ℝ)/s * Real.exp (Vivos.ejeA a U i))
  let g := fun j => |v (der hu j)| * Real.exp (Vivos.ejeB b hu j)
  refine ⟨H,Vivos.matriz M a b hu,f,g,Real.log ((∏ i, f i)*(∏ j, g j)),hd,hf,hg,?_,?_⟩
  · intro i j
    rw [hh]
    have h0 := he.2.2.2.1 (izq U i) (der hu j)
    have h1 := congrArg abs h0
    rw [abs_mul,abs_mul,abs_of_nonneg (he.1.entrada _ _).1] at h1
    have hp : 0 ≤ (if (izq U i,der hu j) ∈ A then (1:ℝ) else 0) := by split <;> simp
    rw [abs_of_nonneg hp] at h1
    have ht := Vivos.escala M a b hu hs i j
    change M (izq U i) (der hu j) = _ at ht
    rw [h1,ht]
    unfold f g
    ring
  have hu' := prod_ne_zero_iff.mp (left_ne_zero_of_mul he.2.2.2.2.ne')
  have hv' := prod_ne_zero_iff.mp (right_ne_zero_of_mul he.2.2.2.2.ne')
  have hp : 0 < (∏ i, f i) * ∏ j, g j := by
    apply mul_pos
    · refine prod_pos fun i _ => mul_pos (abs_pos.mpr (hu' _ (mem_univ _))) ?_
      exact mul_pos (div_pos hk hs') (Real.exp_pos _)
    exact prod_pos fun j _ => mul_pos (abs_pos.mpr (hv' _ (mem_univ _))) (Real.exp_pos _)
  rw [prod_const_one,one_mul,Real.exp_log hp]

end
end ReinasC2Restos.Plano
