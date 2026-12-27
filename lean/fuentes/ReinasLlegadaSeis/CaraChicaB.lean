import ReinasLlegadaSeis.CaraChicaA

/-!
# L5, segunda parte: combinatoria de un estado de la cara

Un estado D tiene filas vivas `ccF`, columnas vivas `ccE` y oblicuas vivas `ccO`. Una casilla permitida está
viva si todas sus líneas lo están (`ccV`).

* `ccSuma`, `ccFila`, `ccColumna`, `ccOblicua`: sumas por átomos leídas en las casillas.
* `ccLineas`: suma sobre las líneas de D.
* `ccTallas`: tamaños de las tres familias en todo estado alcanzable.
* `ccMuertasFila`, `ccMuertasColumna`, `ccCarga`: masa perdida en cada fila y columna y carga de cada oblicua.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasMascara (cuatro cardCuatro tipoComun)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open Cara (celda oblicuas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
  {D : Finset ℕ} {T : Finset (Fin n)}

def ccF (R : Fin s → Fin n) (D : Finset ℕ) : Finset (Fin s) := univ.filter fun i => (R i).val ∈ D
def ccE (G : Fin s → Fin n) (D : Finset ℕ) : Finset (Fin s) := univ.filter fun j => n+(G j).val ∈ D
def ccO (n : ℕ) (D : Finset ℕ) : Finset ℕ := (oblicuas n).filter (· ∈ D)

/-- Oblicuas de una casilla; las torres no tienen. -/
def ccK (R G : Fin s → Fin n) (Y : Finset (Fin s)) (i j : Fin s) : Finset ℕ :=
  (celda R G Y i j).filter (· ∈ oblicuas n)

/-- Casilla permitida con todas sus líneas vivas. -/
def ccV (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (D : Finset ℕ) (i j : Fin s) :
    Prop := (i,j) ∈ A ∧ celda R G Y i j ⊆ D

/-- Matriz de masas de las casillas vivas. -/
def ccN (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (D : Finset ℕ)
    (q : Finset ℕ → ℝ) (i j : Fin s) : ℝ := if ccV R G A Y D i j then q (celda R G Y i j) else 0

theorem ccEnF {i : Fin s} : i ∈ ccF R D ↔ (R i).val ∈ D := by simp [ccF]
theorem ccEnE {j : Fin s} : j ∈ ccE G D ↔ n+(G j).val ∈ D := by simp [ccE]
theorem ccEnO {k : ℕ} : k ∈ ccO n D ↔ k ∈ oblicuas n ∧ k ∈ D := by simp [ccO]

theorem ccFilaNo {i : Fin s} : (R i).val ∉ oblicuas n := by
  intro h
  have := (mem_Ico.mp h).1
  omega

theorem ccColNo {j : Fin s} : n+(G j).val ∉ oblicuas n := by
  intro h
  have := (mem_Ico.mp h).1
  omega

/-- Las líneas de una casilla. -/
theorem ccCelda (i j : Fin s) : celda R G Y i j = insert (R i).val (insert (n+(G j).val) (ccK R G Y i j)) := by
  ext k
  simp only [ccK,mem_insert,mem_filter]
  constructor
  · intro hk
    by_cases ho : k ∈ oblicuas n
    · exact .inr (.inr ⟨hk,ho⟩)
    · have ho' : ¬ (2*n ≤ k ∧ k < 6*n) := fun h => ho (mem_Ico.mpr h)
      unfold celda at hk
      split at hk
      · simp only [cuatro,mem_insert,mem_singleton] at hk
        omega
      · simp only [mem_insert,mem_singleton] at hk
        omega
  · rintro (rfl|rfl|h)
    · unfold celda
      split <;> simp [cuatro]
    · unfold celda
      split <;> simp [cuatro]
    · exact h.1

theorem ccLee (φ : ℕ → ℝ) (i j : Fin s) :
    ∑ k ∈ celda R G Y i j, φ k = φ (R i).val + φ (n+(G j).val) + ∑ k ∈ ccK R G Y i j, φ k := by
  rw [ccCelda,sum_insert,sum_insert,← add_assoc]
  · exact fun h => ccColNo (mem_filter.mp h).2
  · rw [mem_insert]
    rintro (h|h)
    · omega
    · exact ccFilaNo (mem_filter.mp h).2

theorem ccDos (i j : Fin s) : (ccK R G Y i j).card ≤ 2 := by
  have h1 : (celda R G Y i j).card ≤ 4 := by
    unfold celda
    split
    · rw [cardCuatro]
    · exact (card_insert_le _ _).trans (by simp)
  rw [ccCelda,card_insert_of_not_mem,card_insert_of_not_mem] at h1
  · omega
  · exact fun h => ccColNo (mem_filter.mp h).2
  · rw [mem_insert]
    rintro (h|h)
    · omega
    · exact ccFilaNo (mem_filter.mp h).2

theorem ccInyectiva (hR : Function.Injective R) (hG : Function.Injective G) :
    Function.Injective fun x : Fin s × Fin s => celda R G Y x.1 x.2 := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only at h
  have h1 : (R i).val ∈ celda R G Y k l := by
    rw [← h]; exact (Cara.fila hR _ _ _).mpr rfl
  have h2 : n+(G j).val ∈ celda R G Y k l := by
    rw [← h]; exact (Cara.columna hG _ _ _).mpr rfl
  exact Prod.ext ((Cara.fila hR _ _ _).mp h1) ((Cara.columna hG _ _ _).mp h2)

/-- En una fila, cada oblicua pasa por una casilla como mucho. -/
theorem ccUna (hG : Function.Injective G) {k : ℕ} {i j j' : Fin s} (h : k ∈ ccK R G Y i j)
    (h' : k ∈ ccK R G Y i j') : j = j' := by
  obtain ⟨h1,ho⟩ := mem_filter.mp h
  have h2 := (mem_filter.mp h').1
  have ho' := (mem_Ico.mp ho).1
  unfold celda at h1 h2
  by_cases hi : i ∈ Y
  · rw [if_pos hi] at h1 h2
    rcases tipoComun (mem_inter.mpr ⟨h1,h2⟩) with ⟨hk,_⟩|⟨hk,_⟩|⟨_,h⟩|⟨_,h⟩
    · omega
    · omega
    · refine hG (Fin.ext ?_)
      simp only [ReinasEnergia.idD] at h
      omega
    · refine hG (Fin.ext ?_)
      simp only [ReinasEnergia.idA] at h
      omega
  · rw [if_neg hi] at h1
    simp only [mem_insert,mem_singleton] at h1
    omega

theorem ccKFila {k : ℕ} {i j : Fin s} (h : k ∈ ccK R G Y i j) : i ∈ Y := by
  obtain ⟨h1,ho⟩ := mem_filter.mp h
  by_contra hi
  have := (mem_Ico.mp ho).1
  rw [celda,if_neg hi] at h1
  simp only [mem_insert,mem_singleton] at h1
  omega

/-! ## Sumas por átomos -/

theorem ccSuma (hR : Function.Injective R) (hG : Function.Injective G) (p f : Finset ℕ → ℝ)
    (hp : ∀ a, a ∉ Cara.atomos R G A Y → p a = 0) :
    ∑ a ∈ fibrasFila (catalogoCara R G) D, p a * f a =
      ∑ i, ∑ j, ccN R G A Y D p i j * f (celda R G Y i j) + ∑ k ∈ ccO n D, p {k} * f {k} := by
  have h1 : fibrasFila (Cara.atomos R G A Y) D ⊆ fibrasFila (catalogoCara R G) D :=
    filter_subset_filter _ incluye
  rw [← sum_subset h1 (fun a ha hn => by
    rw [hp a (fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp ha).2⟩)),zero_mul])]
  have h2 : fibrasFila (Cara.atomos R G A Y) D =
      ((univ.filter fun x : Fin s × Fin s => ccV R G A Y D x.1 x.2).image fun x => celda R G Y x.1 x.2) ∪
        (ccO n D).image fun k => ({k} : Finset ℕ) := by
    ext a
    rw [fibrasFila,mem_filter,Cara.enAtomo,mem_union,mem_image,mem_image]
    constructor
    · rintro ⟨⟨i,j,hA,rfl⟩|⟨k,hk,rfl⟩,hD⟩
      · exact .inl ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hA,hD⟩,rfl⟩
      · exact .inr ⟨k,ccEnO.mpr ⟨hk,singleton_subset_iff.mp hD⟩,rfl⟩
    · rintro (⟨⟨i,j⟩,h,rfl⟩|⟨k,hk,rfl⟩)
      · obtain ⟨_,hA,hD⟩ := mem_filter.mp h
        exact ⟨.inl ⟨i,j,hA,rfl⟩,hD⟩
      · obtain ⟨h1,h2⟩ := ccEnO.mp hk
        exact ⟨.inr ⟨k,h1,rfl⟩,singleton_subset_iff.mpr h2⟩
  rw [h2,sum_union,sum_image (ccInyectiva hR hG).injOn,sum_image (fun _ _ _ _ h => singleton_injective h)]
  · congr 1
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold ccN
    split_ifs <;> simp
  · rw [disjoint_left]
    intro a h h'
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,hk⟩ := mem_image.mp h'
    have h1 : (R i).val ∈ celda R G Y i j := by rw [ccCelda]; exact mem_insert_self _ _
    have h2 : n+(G j).val ∈ celda R G Y i j := by
      rw [ccCelda]; exact mem_insert_of_mem (mem_insert_self _ _)
    simp only at hk
    rw [← hk,mem_singleton] at h1 h2
    omega

theorem ccFila (hR : Function.Injective R) (hG : Function.Injective G) (p f : Finset ℕ → ℝ)
    (hp : ∀ a, a ∉ Cara.atomos R G A Y → p a = 0) (i : Fin s) :
    ∑ a ∈ fibrasFila (catalogoCara R G) D, p a * ((if (R i).val ∈ a then 1 else 0) * f a) =
      ∑ j, ccN R G A Y D p i j * f (celda R G Y i j) := by
  rw [ccSuma hR hG p _ hp]
  have h1 : ∑ k ∈ ccO n D, p {k} * ((if (R i).val ∈ ({k} : Finset ℕ) then 1 else 0) * f {k}) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [if_neg]
    · simp
    · rw [mem_singleton]
      rintro rfl
      exact ccFilaNo (ccEnO.mp hk).1
  rw [h1,add_zero,sum_eq_single i]
  · refine sum_congr rfl fun j _ => ?_
    rw [if_pos ((Cara.fila hR _ _ _).mpr rfl),one_mul]
  · intro i' _ hne
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg fun h => hne ((Cara.fila hR _ _ _).mp h).symm]
    simp
  · simp

theorem ccColumna (hR : Function.Injective R) (hG : Function.Injective G) (p f : Finset ℕ → ℝ)
    (hp : ∀ a, a ∉ Cara.atomos R G A Y → p a = 0) (j : Fin s) :
    ∑ a ∈ fibrasFila (catalogoCara R G) D, p a * ((if n+(G j).val ∈ a then 1 else 0) * f a) =
      ∑ i, ccN R G A Y D p i j * f (celda R G Y i j) := by
  rw [ccSuma hR hG p _ hp]
  have h1 : ∑ k ∈ ccO n D, p {k} * ((if n+(G j).val ∈ ({k} : Finset ℕ) then 1 else 0) * f {k}) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [if_neg]
    · simp
    · rw [mem_singleton]
      rintro rfl
      exact ccColNo (ccEnO.mp hk).1
  rw [h1,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · rw [if_pos ((Cara.columna hG _ _ _).mpr rfl),one_mul]
  · intro j' _ hne
    rw [if_neg fun h => hne ((Cara.columna hG _ _ _).mp h).symm]
    simp
  · simp

theorem ccOblicua (hR : Function.Injective R) (hG : Function.Injective G) (p f : Finset ℕ → ℝ)
    (hp : ∀ a, a ∉ Cara.atomos R G A Y → p a = 0) {k : ℕ} (hk : k ∈ ccO n D) :
    ∑ a ∈ fibrasFila (catalogoCara R G) D, p a * ((if k ∈ a then 1 else 0) * f a) =
      p {k} * f {k} +
        ∑ i, ∑ j, (if k ∈ ccK R G Y i j then ccN R G A Y D p i j else 0) * f (celda R G Y i j) := by
  rw [ccSuma hR hG p _ hp,add_comm]
  congr 1
  · rw [sum_eq_single_of_mem k hk]
    · simp
    · intro l _ hne
      rw [if_neg fun h => hne (mem_singleton.mp h).symm]
      simp
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : k ∈ ccK R G Y i j ↔ k ∈ celda R G Y i j :=
      ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(ccEnO.mp hk).1⟩⟩
    simp only [this]
    split_ifs <;> simp

/-- Suma sobre las líneas del estado. -/
theorem ccLineas (hR : Function.Injective R) (hG : Function.Injective G) (hD : D ⊆ Cara.lineas R G)
    (g : ℕ → ℝ) :
    ∑ k ∈ D, g k = ∑ i ∈ ccF R D, g (R i).val + ∑ j ∈ ccE G D, g (n+(G j).val) + ∑ k ∈ ccO n D, g k := by
  have h : D = ((ccF R D).image fun i => (R i).val) ∪ (((ccE G D).image fun j => n+(G j).val) ∪ ccO n D) := by
    ext k
    rw [mem_union,mem_union,mem_image,mem_image,ccEnO]
    constructor
    · intro hk
      rcases (Cara.ejes k).mp (hD hk) with ⟨i,rfl⟩|⟨j,rfl⟩|h
      · exact .inl ⟨i,ccEnF.mpr hk,rfl⟩
      · exact .inr (.inl ⟨j,ccEnE.mpr hk,rfl⟩)
      · exact .inr (.inr ⟨h,hk⟩)
    · rintro (⟨i,h,rfl⟩|⟨j,h,rfl⟩|h)
      · exact ccEnF.mp h
      · exact ccEnE.mp h
      · exact h.2
  refine (sum_congr h fun _ _ => rfl).trans ?_
  rw [sum_union,sum_union,sum_image (fun i _ j _ h => hR (Fin.ext h)),
    sum_image (fun i _ j _ h => hG (Fin.ext (Nat.add_left_cancel h))),← add_assoc]
  · rw [disjoint_left]
    intro k h1 h2
    obtain ⟨j,_,rfl⟩ := mem_image.mp h1
    exact ccColNo (ccEnO.mp h2).1
  · rw [disjoint_left]
    intro k h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    rcases mem_union.mp h2 with h2|h2
    · obtain ⟨j,_,h⟩ := mem_image.mp h2
      omega
    · exact ccFilaNo (ccEnO.mp h2).1

/-! ## Tamaños -/

theorem ccTallas (hR : Function.Injective R) (hG : Function.Injective G)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T) :
    D ⊆ Cara.lineas R G ∧ (ccF R D).card = talla n D ∧ (ccE G D).card = talla n D ∧
      s ≤ talla n D + Y.card ∧ talla n D ≤ s ∧ ((oblicuas n).filter (· ∉ D)).card ≤ 2*Y.card := by
  obtain ⟨H,ht⟩ := fondoEstado hR hG h
  have hD := (conservaFilas (Cara.tipos R G A Y) h).1
  have h1 : (ccF R D).image (fun i => (R i).val) = ejesF n D := by
    ext k
    rw [mem_image,enFilas]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨ccEnF.mp hi,(R i).isLt⟩
    · rintro ⟨hk,hlt⟩
      rcases (Cara.ejes k).mp (hD hk) with ⟨i,rfl⟩|⟨j,rfl⟩|h
      · exact ⟨i,ccEnF.mpr hk,rfl⟩
      · omega
      · have := (mem_Ico.mp h).1; omega
  have h2 : (ccE G D).image (fun j => n+(G j).val) = ejesC n D := by
    ext k
    rw [mem_image,enColumnas]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨ccEnE.mp hj,by omega,by omega⟩
    · rintro ⟨hk,hge,hlt⟩
      rcases (Cara.ejes k).mp (hD hk) with ⟨i,rfl⟩|⟨j,rfl⟩|h
      · have := (R i).isLt; omega
      · exact ⟨j,ccEnE.mpr hk,rfl⟩
      · have := (mem_Ico.mp h).1; omega
  have h3 : (ccF R D).card = talla n D := by
    rw [talla,← h1,card_image_of_injective _ fun i j h => hR (Fin.ext h)]
  have h4 : (ccE G D).card = talla n D := by
    rw [← H.nc,← h2,card_image_of_injective _ fun i j h => hG (Fin.ext (Nat.add_left_cancel h))]
  refine ⟨hD,h3,h4,by omega,?_,?_⟩
  · rw [← h3]
    exact (card_le_univ _).trans (by simp)
  · have key : ((oblicuas n).filter (· ∉ D)).card + 2*T.card ≤ 2*(Y.image R).card := by
      clear H ht hD h1 h2 h3 h4
      induction h with
      | inicio =>
        have : (oblicuas n).filter (· ∉ Cara.lineas R G) = ∅ :=
          filter_eq_empty_iff.mpr fun k hk h => h ((Cara.ejes k).mpr (.inr (.inr hk)))
        rw [this,card_empty,zero_add]
      | @hijo D T j e h hj he _ ih =>
        have h5 : (e.filter (· ∈ oblicuas n)).card ≤ 2 := by
          rcases (Cara.enAtomo e).mp (mem_filter.mp (mem_filter.mp he).1).1 with ⟨a,b,_,rfl⟩|⟨k,_,rfl⟩
          · exact ccDos a b
          · exact (card_filter_le _ _).trans (by simp)
        have h6 : (oblicuas n).filter (· ∉ D \ e) ⊆
            (oblicuas n).filter (· ∉ D) ∪ e.filter (· ∈ oblicuas n) := by
          intro k hk
          obtain ⟨h1,h2⟩ := mem_filter.mp hk
          by_cases hd : k ∈ D
          · have : k ∈ e := by
              by_contra hn
              exact h2 (mem_sdiff.mpr ⟨hd,hn⟩)
            exact mem_union_right _ (mem_filter.mpr ⟨this,h1⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨h1,hd⟩)
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        have h8 := card_erase_of_mem hj
        have h9 : 0 < T.card := card_pos.mpr ⟨_,hj⟩
        omega
    rw [card_image_of_injective _ hR] at key
    omega

/-! ## Masa perdida y carga -/

variable {M : Fin s → Fin s → ℝ} {C' : ℝ}

theorem ccMuertasFila (hG : Function.Injective G) (hC : 0 ≤ C')
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ C') (h0 : ∀ i j, (i,j) ∉ A → M i j = 0)
    (ho : ((oblicuas n).filter (· ∉ D)).card ≤ 2*Y.card) {i : Fin s} (hi : i ∈ ccF R D) :
    ∑ j ∈ ccE G D, (if ccV R G A Y D i j then 0 else M i j) ≤ 2*Y.card*C' := by
  let S := ((oblicuas n).filter (· ∉ D)).biUnion fun k => univ.filter fun j => k ∈ ccK R G Y i j
  have h1 : S.card ≤ 2*Y.card := by
    refine (card_biUnion_le_card_mul _ _ 1 fun k _ => ?_).trans (by rw [mul_one]; exact ho)
    exact card_le_one.mpr fun a ha b hb => ccUna hG (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h2 : ∀ j ∈ ccE G D, (if ccV R G A Y D i j then 0 else M i j) ≤ if j ∈ S then C' else 0 := by
    intro j hj
    by_cases hv : ccV R G A Y D i j
    · rw [if_pos hv]
      split_ifs
      exacts [hC,le_rfl]
    · rw [if_neg hv]
      by_cases hA : (i,j) ∈ A
      · have hs : ¬ celda R G Y i j ⊆ D := fun h => hv ⟨hA,h⟩
        obtain ⟨k,hk,hkD⟩ := not_subset.mp hs
        rw [ccCelda,mem_insert,mem_insert] at hk
        rcases hk with rfl|rfl|hk
        · exact (hkD (ccEnF.mp hi)).elim
        · exact (hkD (ccEnE.mp hj)).elim
        · rw [if_pos (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨(mem_filter.mp hk).2,hkD⟩,
            by simpa using hk⟩)]
          exact (hM i j).2
      · rw [h0 i j hA]
        split_ifs
        exacts [hC,le_rfl]
  refine (sum_le_sum h2).trans ((sum_le_univ_sum_of_nonneg fun j => ?_).trans ?_)
  · split_ifs
    exacts [hC,le_rfl]
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC
    have : (univ.filter (· ∈ S)).card = S.card := by simp
    rw [this]
    exact_mod_cast h1

theorem ccMuertasColumna (hC : 0 ≤ C')
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ C') (h0 : ∀ i j, (i,j) ∉ A → M i j = 0) {j : Fin s} (hj : j ∈ ccE G D) :
    ∑ i ∈ ccF R D, (if ccV R G A Y D i j then 0 else M i j) ≤ Y.card*C' := by
  have h2 : ∀ i ∈ ccF R D, (if ccV R G A Y D i j then 0 else M i j) ≤ if i ∈ Y then C' else 0 := by
    intro i hi
    by_cases hv : ccV R G A Y D i j
    · rw [if_pos hv]
      split_ifs
      exacts [hC,le_rfl]
    · rw [if_neg hv]
      by_cases hA : (i,j) ∈ A
      · have hs : ¬ celda R G Y i j ⊆ D := fun h => hv ⟨hA,h⟩
        obtain ⟨k,hk,hkD⟩ := not_subset.mp hs
        rw [ccCelda,mem_insert,mem_insert] at hk
        rcases hk with rfl|rfl|hk
        · exact (hkD (ccEnF.mp hi)).elim
        · exact (hkD (ccEnE.mp hj)).elim
        · rw [if_pos (ccKFila hk)]
          exact (hM i j).2
      · rw [h0 i j hA]
        split_ifs
        exacts [hC,le_rfl]
  refine (sum_le_sum h2).trans ((sum_le_univ_sum_of_nonneg fun j => ?_).trans ?_)
  · split_ifs
    exacts [hC,le_rfl]
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp

/-- Carga de una oblicua: una casilla por cada fila de Y como mucho. -/
theorem ccCarga (hG : Function.Injective G) {N : Fin s → Fin s → ℝ} (hC : 0 ≤ C')
    (hN : ∀ i j, 0 ≤ N i j ∧ N i j ≤ C') (k : ℕ) :
    ∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0) ≤ Y.card*C' := by
  have h1 : ∀ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0) ≤ if i ∈ Y then C' else 0 := by
    intro i
    by_cases hj : ∃ j, k ∈ ccK R G Y i j
    · obtain ⟨j,hj⟩ := hj
      rw [if_pos (ccKFila hj),sum_eq_single j]
      · rw [if_pos hj]
        exact (hN i j).2
      · intro j' _ hne
        exact if_neg fun h => hne (ccUna hG h hj)
      · simp
    · rw [sum_eq_zero fun j _ => if_neg fun h => hj ⟨j,h⟩]
      split_ifs
      exacts [hC,le_rfl]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp

end
end ReinasLlegadaSeis
