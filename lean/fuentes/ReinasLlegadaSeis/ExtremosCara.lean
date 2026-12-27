import ReinasLlegadaSeis.ExtremosCaraE
import ReinasLlegadaSeis.ExtremosCaraF

/-!
# Extremos de la cara: leyes L2 y L3

* `ecExtremo : LeyExtremoFisico`: con todas las filas activas, el potencial de la cara es el del proceso físico.
* `ecCarta : LeyCartaHoja`: en una hoja de la cara hay carta equilibrada y el potencial es q + P_J(D).

Las dos salen de la misma invariancia (`ecInvariante`): en L2 las líneas que sobran son las oblicuas muertas; en
L3, todas las oblicuas, y además se renombran las filas y las columnas.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Fisica ReinasC2Fisica.Cara
open ReinasDiscos.Ancla (Clase)
open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (filasOriginales colOriginal)
open ReinasRefina (ejesF ejesC)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600

/-- Ley L2. -/
theorem ecExtremo : LeyExtremoFisico := by
  intro n t J C σ α π q R G M u v _ hσ hα ht hz hc h he
  exact ecExtremoEn hσ hα ht hz hc h he

variable {n s m J : ℕ} {R G : Fin s → Fin n} {Y : Finset (Fin s)} {A : Finset (Fin s × Fin s)}
  {L : Finset ℕ} {D : Fin m → Fin m → ℝ} {f g : Fin m → ℝ}

/-! ## Las masas de la hoja en las líneas de la cara -/

/-- Potencial de línea de la hoja: −log f en las filas, −log g en las columnas y cero en las oblicuas. -/
def ecPot (H : PlanoTorres m (atomos R G A Y) L (fun _ => 1)) (f g : Fin m → ℝ) : ℕ → ℝ :=
  Function.extend (Sum.elim H.fila H.col) (Sum.elim (fun i => -Real.log (f i)) fun j => -Real.log (g j))
    fun _ => 0

/-- Masas de la hoja en el catálogo de la cara. -/
def ecMasa (H : PlanoTorres m (atomos R G A Y) L (fun _ => 1)) (f g : Fin m → ℝ) (a : Finset ℕ) : ℝ :=
  if a ∈ fibrasFila (catalogoCara R G) L then pesoCara R G A Y a * Real.exp (∑ i ∈ a, ecPot H f g i) else 0

variable (H : PlanoTorres m (atomos R G A Y) L (fun _ => 1))

theorem ecPotFila (i : Fin m) : ecPot H f g (H.fila i) = -Real.log (f i) := by
  have hi : Function.Injective (Sum.elim H.fila H.col) := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (H.hf h)
    · exact (H.hfc i j h).elim
    · exact (H.hfc j i h.symm).elim
    · exact congrArg _ (H.hc h)
  exact hi.extend_apply (Sum.elim (fun i => -Real.log (f i)) fun j => -Real.log (g j)) _ (.inl i)

theorem ecPotCol (j : Fin m) : ecPot H f g (H.col j) = -Real.log (g j) := by
  have hi : Function.Injective (Sum.elim H.fila H.col) := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (H.hf h)
    · exact (H.hfc i j h).elim
    · exact (H.hfc j i h.symm).elim
    · exact congrArg _ (H.hc h)
  exact hi.extend_apply (Sum.elim (fun i => -Real.log (f i)) fun j => -Real.log (g j)) _ (.inr j)

theorem ecPotVac {v : ℕ} (hv : v ∈ H.V) : ecPot H f g v = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨i|j,h⟩
  · have h : H.fila i = v := h
    exact H.hfv i (h ▸ hv)
  · have h : H.col j = v := h
    exact H.hcv j (h ▸ hv)

/-- Las vacantes de la hoja son oblicuas. -/
theorem ecVacOblicua {v : ℕ} (hv : v ∈ H.V) : v ∈ oblicuas n := by
  rcases (enAtomo _).mp (mem_filter.mp (H.vacantes v hv)).1 with ⟨i,j,_,h⟩|⟨k,hk,h⟩
  · exfalso
    have h1 : (R i).val ∈ ({v} : Finset ℕ) ∧ n+(G j).val ∈ ({v} : Finset ℕ) := by
      rw [← h]
      unfold celda
      split
      · exact ⟨(filasOriginales _ _ _).mpr rfl,(colOriginal _ _ _).mpr rfl⟩
      · exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩
    have := (R i).isLt
    rw [mem_singleton,mem_singleton] at h1
    omega
  · exact singleton_injective h ▸ hk

/-- En una hoja sólo llevan peso las torres del plano y las vacantes. -/
theorem ecClasifica (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n) {a : Finset ℕ}
    (ha : a ∈ fibrasFila (atomos R G A Y) L) : (∃ i j, a = H.par i j) ∨ ∃ v ∈ H.V, a = {v} := by
  obtain ⟨ha',hL⟩ := mem_filter.mp ha
  rcases (enAtomo _).mp ha' with ⟨i,j,_,h⟩|⟨k,hk,rfl⟩
  · left
    have h1 : (R i).val ∈ a := by
      rw [← h]
      unfold celda
      split
      · exact (filasOriginales _ _ _).mpr rfl
      · exact mem_insert_self _ _
    have h2 := (R i).isLt
    rcases (H.particion _).mp (hL h1) with ⟨x,hx⟩|⟨y,hy⟩|hv
    · obtain ⟨y,hy⟩ := H.enFila a ha one_ne_zero x (hx ▸ h1)
      exact ⟨x,y,hy⟩
    · have := (hc y).1
      omega
    · have := (mem_Ico.mp (ecVacOblicua H hv)).1
      omega
  · right
    have h1 := (mem_Ico.mp hk).1
    rcases (H.particion k).mp (hL (mem_singleton_self k)) with ⟨x,hx⟩|⟨y,hy⟩|hv
    · have := hf x
      omega
    · have := (hc y).2
      omega
    · exact ⟨k,hv,rfl⟩

theorem ecParEnL (i j : Fin m) : H.par i j ⊆ L :=
  insert_subset ((H.particion _).mpr (.inl ⟨i,rfl⟩))
    (singleton_subset_iff.mpr ((H.particion _).mpr (.inr (.inl ⟨j,rfl⟩))))

theorem ecParCatalogo (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n)
    (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n) (i j : Fin m) :
    H.par i j ∈ fibrasFila (catalogoCara R G) L := by
  have hL := ecParEnL H i j
  refine mem_filter.mpr ⟨enCatalogo.mpr (.inr ⟨H.fila i,enFilas.mpr ⟨hR (hL (mem_insert_self _ _)),hf i⟩,
    H.col j,enColumnas.mpr ⟨hR (hL (mem_insert_of_mem (mem_singleton_self _))),hc j⟩,rfl⟩),hL⟩

/-- La masa de una torre es la entrada de la matriz equilibrada. -/
theorem ecMasaTorre (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n)
    (hH : ∀ i j, H.entrada i j = f i * g j * D i j) (hp : ∀ i, 0 < f i) (hq : ∀ j, 0 < g j) (i j : Fin m) :
    ecMasa H f g (H.par i j) = D i j := by
  have h1 : pesoCara R G A Y (H.par i j) = f i * g j * D i j := by
    rw [← hH,PlanoTorres.entrada,pesoCara]
    exact if_congr ⟨fun h => mem_filter.mpr ⟨h,ecParEnL H i j⟩,fun h => (mem_filter.mp h).1⟩ rfl rfl
  have h2 : ∑ k ∈ H.par i j, ecPot H f g k = -Real.log (f i) + -Real.log (g j) := by
    rw [PlanoTorres.par,sum_pair (H.hfc i j),ecPotFila,ecPotCol]
  rw [ecMasa,if_pos (ecParCatalogo H hR hf hc i j),h1,h2,Real.exp_add,Real.exp_neg,Real.exp_neg,
    Real.exp_log (hp i),Real.exp_log (hq j)]
  have := (hp i).ne'
  have := (hq j).ne'
  field_simp

theorem ecMasaVac {v : ℕ} (hv : v ∈ H.V) : ecMasa H f g {v} = 1 := by
  have h := mem_filter.mp (H.vacantes v hv)
  have h' : {v} ∈ fibrasFila (catalogoCara R G) L := mem_filter.mpr ⟨incluye h.1,h.2⟩
  rw [ecMasa,if_pos h',pesoUno h.1,sum_singleton,ecPotVac H hv,Real.exp_zero,
    one_mul]

theorem ecMasaNoCero (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n) {a : Finset ℕ}
    (h : ecMasa H f g a ≠ 0) : (∃ i j, a = H.par i j) ∨ ∃ v ∈ H.V, a = {v} := by
  unfold ecMasa at h
  split at h
  next ha =>
    exact ecClasifica H hf hc (mem_filter.mpr ⟨noCero.mp (left_ne_zero_of_mul h),(mem_filter.mp ha).2⟩)
  next => exact (h rfl).elim

/-- Suma ponderada por las masas de la hoja: torres del plano y vacantes. -/
theorem ecSumaPlano (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n)
    (hH : ∀ i j, H.entrada i j = f i * g j * D i j) (hp : ∀ i, 0 < f i) (hq : ∀ j, 0 < g j)
    (φ : Finset ℕ → ℝ) : ∑ a ∈ fibrasFila (catalogoCara R G) L, ecMasa H f g a * φ a =
      ∑ e : Fin m × Fin m, D e.1 e.2 * φ (H.par e.1 e.2) + ∑ v ∈ H.V, φ {v} := by
  let S := (univ : Finset (Fin m × Fin m)).image fun e => H.par e.1 e.2
  let V := H.V.image fun v => ({v} : Finset ℕ)
  have hinj : Function.Injective fun e : Fin m × Fin m => H.par e.1 e.2 := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have h : H.par i j = H.par k l := h
    exact Prod.ext ((H.enParFila i k l).mp (h ▸ (H.enParFila i i j).mpr rfl))
      ((H.enParCol j k l).mp (h ▸ (H.enParCol j i j).mpr rfl))
  have hdis : Disjoint S V := by
    refine disjoint_left.mpr fun a ha hv => ?_
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,h⟩ := mem_image.mp hv
    have h : ({v} : Finset ℕ) = H.par e.1 e.2 := h
    exact H.fueraPar v hv e.1 e.2 (h ▸ mem_singleton_self v)
  have hsub : S ∪ V ⊆ fibrasFila (catalogoCara R G) L := by
    refine union_subset (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact ecParCatalogo H hR hf hc e.1 e.2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      have h := mem_filter.mp (H.vacantes v hv)
      exact mem_filter.mpr ⟨incluye h.1,h.2⟩
  rw [← sum_subset hsub fun a _ hn => ?_,sum_union hdis,sum_image fun _ _ _ _ h => hinj h,
    sum_image fun _ _ _ _ h => singleton_injective h]
  · congr 1
    · exact sum_congr rfl fun e _ => by rw [ecMasaTorre H hR hf hc hH hp hq]
    · exact sum_congr rfl fun v hv => by rw [ecMasaVac H hv,one_mul]
  · refine not_not.mp fun h0 => ?_
    rcases ecMasaNoCero H hf hc (left_ne_zero_of_mul h0) with ⟨i,j,rfl⟩|⟨v,hv,rfl⟩
    · exact hn (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
    · exact hn (mem_union_right _ (mem_image_of_mem _ hv))

/-- Las masas de la hoja son las equilibradas de la máscara. -/
theorem ecMasasHoja (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n)
    (hH : ∀ i j, H.entrada i j = f i * g j * D i j) (hp : ∀ i, 0 < f i) (hq : ∀ j, 0 < g j)
    (h1 : ∀ i, ∑ j, D i j = 1) (h2 : ∀ j, ∑ i, D i j = 1) :
    Masas (catalogoCara R G) (pesoCara R G A Y) L (ecMasa H f g) := by
  refine ⟨fun a ha => if_neg ha,⟨ecPot H f g,fun a ha => if_pos ha⟩,fun k hk => ?_⟩
  have h := ecSumaPlano H hR hf hc hH hp hq fun a => if k ∈ a then 1 else 0
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at h
  rw [ramaFila,h,sum_filter]
  rcases (H.particion k).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩|hv
  · have h0 : ∑ v ∈ H.V with H.fila i ∈ ({v} : Finset ℕ), (1:ℝ) = 0 := by
      rw [filter_false_of_mem fun v hv h => H.hfv i (by rwa [mem_singleton.mp h]),sum_empty]
    simp only [H.enParFila,h0,add_zero,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem i (mem_univ i) fun x _ hx => by simp [hx.symm]]
    simpa using h1 i
  · have h0 : ∑ v ∈ H.V with H.col j ∈ ({v} : Finset ℕ), (1:ℝ) = 0 := by
      rw [filter_false_of_mem fun v hv h => H.hcv j (by rwa [mem_singleton.mp h]),sum_empty]
    simp only [H.enParCol,h0,add_zero,Fintype.sum_prod_type_right]
    rw [sum_eq_single_of_mem j (mem_univ j) fun x _ hx => by simp [hx.symm]]
    simpa using h2 j
  · have h0 (e : Fin m × Fin m) : k ∉ H.par e.1 e.2 := H.fueraPar k hv _ _
    have h3 : H.V.filter (fun v => k ∈ ({v} : Finset ℕ)) = {k} := by
      ext v
      rw [mem_filter,mem_singleton,mem_singleton]
      exact ⟨fun h => h.2.symm,fun h => ⟨h ▸ hv,h.symm⟩⟩
    simp only [h0,if_false,sum_const_zero,zero_add,h3,sum_singleton]

/-! ## La hoja dentro de la cara -/

/-- Nombre en la cara de cada línea de la hoja. -/
def ecNombreHoja (H : PlanoTorres m (atomos R G A Y) L (fun _ => 1)) (k : ℕ) : ℕ :=
  if h : k < m then H.fila ⟨k,h⟩ else if h : k-m < m then H.col ⟨k-m,h⟩ else 0

theorem ecNombreFila (i : Fin m) : ecNombreHoja H i.val = H.fila i := dif_pos i.isLt

theorem ecNombreCol (j : Fin m) : ecNombreHoja H (m+j.val) = H.col j := by
  have h : m+j.val-m = j.val := by omega
  unfold ecNombreHoja
  rw [dif_neg (by omega),dif_pos (by rw [h]; exact j.isLt)]
  exact congrArg H.col (Fin.ext h)

theorem ecImagenHoja : L \ (ReinasC2Pesos.Torres.lineas m).image (ecNombreHoja H) = H.V := by
  have hin (k : ℕ) : k ∈ (ReinasC2Pesos.Torres.lineas m).image (ecNombreHoja H) ↔
      (∃ i, k = H.fila i) ∨ ∃ j, k = H.col j := by
    rw [mem_image]
    constructor
    · rintro ⟨l,hl,rfl⟩
      rcases (ReinasSaldo.Torres.ejes m m l).mp hl with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact .inl ⟨i,ecNombreFila H i⟩
      · exact .inr ⟨j,ecNombreCol H j⟩
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨i.val,(ReinasSaldo.Torres.ejes m m _).mpr (.inl ⟨i,rfl⟩),ecNombreFila H i⟩
      · exact ⟨m+j.val,(ReinasSaldo.Torres.ejes m m _).mpr (.inr ⟨j,rfl⟩),ecNombreCol H j⟩
  ext k
  rw [mem_sdiff,hin,H.particion]
  constructor
  · rintro ⟨h1|h1|h1,h2⟩
    · exact (h2 (.inl h1)).elim
    · exact (h2 (.inr h1)).elim
    · exact h1
  · refine fun h => ⟨.inr (.inr h),?_⟩
    rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact H.hfv i h
    · exact H.hcv j h

theorem ecEncajeHoja (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n) (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n)
    (hH : ∀ i j, H.entrada i j = f i * g j * D i j) (hp : ∀ i, 0 < f i) (hq : ∀ j, 0 < g j) :
    EcEncaje m (catalogo m (ReinasC2Pesos.Torres.lineas m)) (ReinasC2Pesos.Torres.lineas m) (masasHoja D)
      n (catalogoCara R G) L (ecMasa H f g) (ecNombreHoja H) := by
  have hl {k : ℕ} (h : k ∈ ReinasC2Pesos.Torres.lineas m) :
      (∃ i : Fin m, k = i.val) ∨ ∃ j : Fin m, k = m+j.val := (ReinasSaldo.Torres.ejes m m k).mp h
  refine ⟨?_,?_,?_,?_,?_,fun φ => ?_⟩
  · intro a ha b hb h
    rcases hl (mem_coe.mp ha) with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hl (mem_coe.mp hb) with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [ecNombreFila,ecNombreFila] at h
      rw [H.hf h]
    · rw [ecNombreFila,ecNombreCol] at h
      exact (H.hfc _ _ h).elim
    · rw [ecNombreCol,ecNombreFila] at h
      exact (H.hfc _ _ h.symm).elim
    · rw [ecNombreCol,ecNombreCol] at h
      rw [H.hc h]
  · intro k hk
    rcases hl hk with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [ecNombreFila]
      exact (H.particion _).mpr (.inl ⟨i,rfl⟩)
    · rw [ecNombreCol]
      exact (H.particion _).mpr (.inr (.inl ⟨j,rfl⟩))
  · intro k hk
    rcases hl hk with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [ecNombreFila]
      exact iff_of_true (hf i) i.isLt
    · rw [ecNombreCol]
      have := (hc j).1
      omega
  · intro k hk
    rcases hl hk with ⟨i,rfl⟩|⟨j,rfl⟩
    · rw [ecNombreFila]
      have := hf i
      have := i.isLt
      omega
    · rw [ecNombreCol]
      have := (hc j).2
      have := j.isLt
      omega
  · intro v hv hn
    have h : v ∈ H.V := by
      rw [← ecImagenHoja H]
      exact mem_sdiff.mpr ⟨hv,hn⟩
    exact (mem_Ico.mp (ecVacOblicua H h)).1
  · rw [ecSumaPlano H hR hf hc hH hp hq,ecSumaHoja,ecImagenHoja]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [ReinasSaldo.Torres.par,image_insert,image_singleton,ecNombreFila,ecNombreCol]
    rfl

/-- Potencial de una hoja de la cara: covariancia por escala y por nombres. -/
theorem ecValorCarta {C' ρ : ℝ} (hR : L ⊆ lineas R G) (hf : ∀ i, H.fila i < n)
    (hc : ∀ j, n ≤ H.col j ∧ H.col j < 2*n) (hH : ∀ i j, H.entrada i j = f i * g j * D i j)
    (hp : ∀ i, 0 < f i) (hq : ∀ j, 0 < g j) (h1 : ∀ i, ∑ j, D i j = 1) (h2 : ∀ j, ∑ i, D i j = 1)
    (hD : Clase D C' ρ) (hρ : ρ < 1)
    (H₂ : FondoAxial (catalogoCara R G) L (ejesF n L) (ejesC n L) (talla n L)) :
    potCara J R G A Y L = Real.log ((∏ i, f i) * ∏ j, g j) + valorHoja J D := by
  let Lh := ReinasC2Pesos.Torres.lineas m
  have E := ecEncajeHoja H hR hf hc hH hp hq
  have ht : talla m Lh = m := by
    rw [talla,filasHoja]
    exact (ReinasC2Pesos.Torres.fondo m).nr
  have H₁ : FondoAxial (catalogo m Lh) Lh (ejesF m Lh) (ejesC m Lh) (talla m Lh) := by
    rw [ht,catalogoHoja,filasHoja,columnasHoja]
    exact ReinasC2Pesos.Torres.fondo m
  have hbal : potBalance J n (catalogoCara R G) L (ecMasa H f g) = valorHoja J D := by
    refine ecRenombraTorres E H₁ H₂ (by rw [ht]; exact hD.tam) (ecDetHoja hD hρ h1 h2 ht) ?_ ?_ ?_
    · intro k hk
      rcases (ReinasSaldo.Torres.ejes m m k).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩ <;> omega
    · intro i j _
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨e,he⟩
      have h3 := cardCuatro i j
      rw [← he] at h3
      have h4 : (ReinasSaldo.Torres.par m e).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      omega
    · intro i j _
      refine not_not.mp fun h0 => ?_
      have h3 := cardCuatro i j
      rcases ecMasaNoCero H hf hc h0 with ⟨a,b,he⟩|⟨v,_,he⟩
      · rw [he] at h3
        have h4 : (H.par a b).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        omega
      · rw [he,card_singleton] at h3
        omega
  have hM := ecMasasHoja H hR hf hc hH hp hq h1 h2
  have hs : ∑ k ∈ L, ecPot H f g k = -Real.log ((∏ i, f i) * ∏ j, g j) := by
    rw [← ecSumaLineas hM.eq (ecPot H f g),ecSumaPlano H hR hf hc hH hp hq]
    have h3 (e : Fin m × Fin m) : ∑ k ∈ H.par e.1 e.2, ecPot H f g k =
        -Real.log (f e.1) + -Real.log (g e.2) := by
      rw [PlanoTorres.par,sum_pair (H.hfc _ _),ecPotFila,ecPotCol]
    have h4 : ∑ v ∈ H.V, ∑ k ∈ ({v} : Finset ℕ), ecPot H f g k = 0 :=
      sum_eq_zero fun v hv => by rw [sum_singleton,ecPotVac H hv]
    rw [h4,add_zero,Real.log_mul (prod_pos fun i _ => hp i).ne' (prod_pos fun j _ => hq j).ne',
      Real.log_prod _ _ fun i _ => (hp i).ne',Real.log_prod _ _ fun j _ => (hq j).ne']
    simp only [h3,mul_add,sum_add_distrib]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type_right]
    simp only [← sum_mul,h1,h2,one_mul,sum_neg_distrib]
    ring
  rw [potCara,potDeMasas pesoNoNeg hM fun a ha => if_pos ha,hbal,hs]
  ring

/-- Ley L3. -/
theorem ecCarta : LeyCartaHoja := by
  intro C σ hC hσ
  obtain ⟨c,δ,hr⟩ := ReinasFisica.Newton.radios hC (sub_pos.mpr hσ)
  refine ⟨min (c/2) (1/4),lt_min (half_pos hr.c0) (by norm_num),min_le_right _ _,?_⟩
  intro n s R G A Y M u v L J hR hG he hy ht
  have hs : (0:ℝ) < s := by exact_mod_cast he.1.tam
  have hy' : (Y.card:ℝ) < c*s := by
    have := hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le)
    linarith [mul_pos hr.c0 hs]
  obtain ⟨H,D,f,g,hf,hc,hD,h1,h2,hH,hp,hq⟩ := ecEquilibra hR hG he hσ hr hy' ht
  have hpos : 0 < (∏ i, f i) * ∏ j, g j := mul_pos (prod_pos fun i _ => hp i) (prod_pos fun j _ => hq j)
  refine ⟨H,D,f,g,Real.log ((∏ i, f i) * ∏ j, g j),hD,h1,h2,hH,?_,?_⟩
  · rw [prod_const_one,one_mul,Real.exp_log hpos]
  · exact ecValorCarta H (conservaFilas (tipos R G A Y) ht).1 hf hc hH hp hq h1 h2 hD (by linarith)
      (fondoEstado hR hG ht).1

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.ecExtremo
#print axioms ReinasLlegadaSeis.ecCarta
