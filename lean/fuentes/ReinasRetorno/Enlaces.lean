import ReinasTerna.Logaritmos
import ReinasTerna.Pago

/-! Descomposición de una familia de enlaces por la componente de una
raíz. La componente de una raíz aislada es un bloque de tamaño uno.

La suma por familias de enlaces y el coeficiente de activación admiten
la misma recurrencia por la raíz. Identificamos sus términos conexos
por inducción, sin enumerar particiones según el tamaño de la familia.
En una máscara corta la ley relativa aporta las masas positivas que
permiten invertir el logaritmo de las prescripciones. -/
namespace ReinasRetorno.Enlaces
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion ReinasNexos
open ReinasNexos.Factores
open Oblicuas (legal vale)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 2000

section Redes
variable {κ : Type} {H J K : Finset κ} {x : κ}
    {S T R U : Finset (Finset κ)} {I : Finset κ}

def lazos (H : Finset κ) := H.powerset.filter (fun I => 2 ≤ I.card)
def todas (H : Finset κ) := (lazos H).powerset
def unidas (H : Finset κ) :=
  (todas H).filter fun S => Bosque.conexa (Hiper.comun id S) H
def conRaiz (H : Finset κ) (x : κ) := H.powerset.filter fun J => x ∈ J

theorem deTodas (hs : S ∈ todas H) (hi : I ∈ S) : I ⊆ H ∧ 2 ≤ I.card := by
  obtain ⟨hu,hc⟩ := mem_filter.mp (mem_powerset.mp hs hi)
  exact ⟨mem_powerset.mp hu,hc⟩

theorem perteneceTodas (h : ∀ I ∈ S, I ⊆ H ∧ 2 ≤ I.card) : S ∈ todas H := by
  exact mem_powerset.mpr fun I hi =>
    mem_filter.mpr ⟨mem_powerset.mpr (h I hi).1,(h I hi).2⟩

theorem deRaiz (h : J ∈ conRaiz H x) : J ⊆ H ∧ x ∈ J :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem entraRaiz (h : J ⊆ H) (hx : x ∈ J) : J ∈ conRaiz H x :=
  mem_filter.mpr ⟨mem_powerset.mpr h,hx⟩

theorem raizAislada (x : κ) : ∅ ∈ unidas {x} := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
  rintro J hJ ⟨a,ha⟩ hn
  exact (hn (Subset.antisymm hJ (singleton_subset_iff.mpr
    ((mem_singleton.mp (hJ ha)) ▸ ha)))).elim

theorem vacia (H : Finset κ) (x : κ) (hx : x ∈ H) :
    {x} ∈ conRaiz H x ∧ (∅ : Finset (Finset κ)) ∈ unidas {x} ∧
      (∅ : Finset (Finset κ)) ∈ todas (H \ {x}) :=
  ⟨mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),mem_singleton_self x⟩,
    raizAislada x,mem_powerset.mpr (empty_subset _)⟩

/-- La partición sobre el soporte de los enlaces se completa con todos
los vértices aislados. Ninguna hipótesis obliga a cubrir H con enlaces. -/
theorem particion (hs : S ∈ todas H) :
    ∃ G : Finset (Finset κ), G.biUnion id = H ∧ Familias.Separadas (Hiper.comun id S) G ∧
      ∀ J ∈ G, J.Nonempty ∧ Bosque.conexa (Hiper.comun id S) J := by
  let A := S.biUnion id
  have ha : A ⊆ H := by
    intro a h
    obtain ⟨I,hi,hai⟩ := mem_biUnion.mp h
    exact (deTodas hs hi).1 hai
  have hy : Symmetric (Hiper.comun id S) := by
    rintro i j ⟨I,hi,hi',hj⟩
    exact ⟨I,hi,hj,hi'⟩
  have hc : ∀ i ∈ A, ∃ j ∈ A, j ≠ i ∧ Hiper.comun id S i j := by
    intro i h
    obtain ⟨I,hi,hii⟩ := mem_biUnion.mp h
    have he : 1 < I.card := (deTodas hs hi).2
    obtain ⟨j,hj,hne⟩ := exists_mem_ne he i
    exact ⟨j,mem_biUnion.mpr ⟨I,hi,hj⟩,hne,I,hi,hii,hj⟩
  obtain ⟨F,hf,hA,hsep⟩ := Familias.particion hy (Subset.refl A) hc
  let G := F ∪ (H \ A).image (fun i => ({i} : Finset κ))
  have clas (J) (hj : J ∈ G) : J ∈ F ∨ ∃ i ∈ H \ A, ({i} : Finset κ) = J :=
    (mem_union.mp hj).imp id mem_image.mp
  have sub (J) (hj : J ∈ F) : J ⊆ A := mem_powerset.mp (mem_filter.mp (hf hj)).1
  have iso (i) (hi : i ∈ H \ A) (j) : ¬ Hiper.comun id S i j := by
    rintro ⟨I,hI,hii,_⟩
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨I,hI,hii⟩)
  refine ⟨G,?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨J,hj,hij⟩ := mem_biUnion.mp hi
      rcases clas J hj with hj' | ⟨j,hj',rfl⟩
      · exact ha (sub J hj' hij)
      exact (mem_singleton.mp hij).symm ▸ (mem_sdiff.mp hj').1
    intro hi
    by_cases hi' : i ∈ A
    · obtain ⟨J,hj,hij⟩ := mem_biUnion.mp (show i ∈ F.biUnion id by rw [hA]; exact hi')
      exact mem_biUnion.mpr ⟨J,mem_union_left _ hj,hij⟩
    exact mem_biUnion.mpr ⟨{i},mem_union_right _ (mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩,rfl⟩),mem_singleton_self i⟩
  · intro J hj K hk hne i hi j hj'
    rcases clas J hj with hjf | ⟨a,ha',rfl⟩ <;> rcases clas K hk with hkf | ⟨b,hb',rfl⟩
    · exact hsep J hjf K hkf hne i hi j hj'
    · obtain rfl := mem_singleton.mp hj'
      exact ⟨fun e => (mem_sdiff.mp hb').2 (e ▸ sub J hjf hi),fun h => iso _ hb' _ (hy h)⟩
    · obtain rfl := mem_singleton.mp hi
      exact ⟨fun e => (mem_sdiff.mp ha').2 (e.symm ▸ sub K hkf hj'),iso _ ha' _⟩
    · obtain rfl := mem_singleton.mp hi
      obtain rfl := mem_singleton.mp hj'
      exact ⟨fun e => hne (by rw [e]),iso _ ha' _⟩
  · intro J hj
    rcases clas J hj with h | ⟨i,_,rfl⟩
    · obtain ⟨h2,hc'⟩ := (mem_filter.mp (hf h)).2
      exact ⟨card_pos.mp (by omega),hc'⟩
    refine ⟨singleton_nonempty _,?_⟩
    rintro K hk ⟨a,h⟩ hn
    exact (hn (Subset.antisymm hk (singleton_subset_iff.mpr ((mem_singleton.mp (hk h)) ▸ h)))).elim

theorem corta (hs : S ∈ todas H) (hx : x ∈ H) :
    ∃ J ∈ conRaiz H x, ∃ R ∈ unidas J, ∃ T ∈ todas (H \ J), R ∪ T = S := by
  obtain ⟨G,hG,hsep,hpart⟩ := particion hs
  obtain ⟨J,hj,hxj⟩ := mem_biUnion.mp (show x ∈ G.biUnion id by rw [hG]; exact hx)
  have sub : J ⊆ H := by rw [← hG]; exact fun _ h => mem_biUnion.mpr ⟨J,hj,h⟩
  have dentro (I : Finset κ) (hi : I ∈ S) (i) (hij : i ∈ J) (hii : i ∈ I) : I ⊆ J := by
    intro j hji
    have hjh := (deTodas hs hi).1 hji
    rw [← hG] at hjh
    obtain ⟨K,hk,hjk⟩ := mem_biUnion.mp hjh
    by_cases e : J = K
    · exact e.symm ▸ hjk
    exact ((hsep J hj K hk e i hij j hjk).2 ⟨I,hi,hii,hji⟩).elim
  let R := S.filter fun I => I ⊆ J
  refine ⟨J,mem_filter.mpr ⟨mem_powerset.mpr sub,hxj⟩,R,mem_filter.mpr ⟨?_,?_⟩,
    S \ R,?_,union_sdiff_of_subset (filter_subset _ _)⟩
  · apply perteneceTodas
    intro I hi
    exact ⟨(mem_filter.mp hi).2,(deTodas hs (mem_filter.mp hi).1).2⟩
  · intro K hk hn he
    obtain ⟨i,hi,j,hj',I,hI,hi',hj''⟩ := (hpart J hj).2 K hk hn he
    exact ⟨i,hi,j,hj',I,mem_filter.mpr ⟨hI,dentro I hI j (hk hj') hj''⟩,hi',hj''⟩
  · apply perteneceTodas
    intro I hi
    obtain ⟨hI,hno⟩ := mem_sdiff.mp hi
    exact ⟨fun i h => mem_sdiff.mpr ⟨(deTodas hs hI).1 h,fun h' => hno
      (mem_filter.mpr ⟨hI,dentro I hI i h' h⟩)⟩,(deTodas hs hI).2⟩

theorem separa (hr : R ∈ todas J) (ht : T ∈ todas (H \ J)) : Disjoint R T := by
  apply disjoint_left.mpr
  intro I hi hi'
  obtain ⟨hiJ,h2⟩ := deTodas hr hi
  obtain ⟨i,hii⟩ := card_pos.mp (show 0 < I.card by omega)
  exact (mem_sdiff.mp ((deTodas ht hi').1 hii)).2 (hiJ hii)

theorem contenido (hj : J ∈ conRaiz H x) (hk : K ∈ conRaiz H x)
    (hr : R ∈ unidas J) (hu : U ∈ unidas K) (ht : T ∈ todas (H \ K))
    (h : R ⊆ U ∪ T) : J ⊆ K := by
  by_contra hn
  have hne : J ∩ K ≠ J := fun e => hn (show J ⊆ K from by rw [← e]; exact inter_subset_right)
  obtain ⟨i,hi,j,hj',I,hI,hi',hj''⟩ := (mem_filter.mp hr).2 (J ∩ K) inter_subset_left
    ⟨x,mem_inter.mpr ⟨(deRaiz hj).2,(deRaiz hk).2⟩⟩ hne
  rcases mem_union.mp (h hI) with hU | hT
  · exact (mem_sdiff.mp hi).2 (mem_inter.mpr
      ⟨(mem_sdiff.mp hi).1,(deTodas (mem_filter.mp hu).1 hU).1 hi'⟩)
  exact (mem_sdiff.mp ((deTodas ht hT).1 hj'')).2 (mem_inter.mp hj').2

theorem deshace (hr : R ∈ todas J) (ht : T ∈ todas (H \ J))
    (hu : U ∈ todas J) (hs : S ∈ todas (H \ J)) (he : R ∪ T = U ∪ S) :
    R ⊆ U ∧ T ⊆ S := by
  constructor
  · intro I hi
    have hh : I ∈ U ∪ S := by rw [← he]; exact mem_union_left _ hi
    exact (mem_union.mp hh).resolve_right (disjoint_left.mp (separa hr hs) hi)
  · intro I hi
    have hh : I ∈ U ∪ S := by rw [← he]; exact mem_union_right _ hi
    exact (mem_union.mp hh).resolve_left (disjoint_left.mp (separa hu ht).symm hi)

def suma (g : Finset κ → ℝ) (B : Finset (Finset (Finset κ))) :=
  ∑ S ∈ B, ∏ I ∈ S, g I

theorem porRaiz (g : Finset κ → ℝ) (hx : x ∈ H) :
    suma g (todas H) = ∑ J ∈ conRaiz H x, suma g (unidas J) * suma g (todas (H \ J)) := by
  let pares := fun J => unidas J ×ˢ todas (H \ J)
  have hp (J) : suma g (unidas J) * suma g (todas (H \ J)) =
      ∑ p ∈ pares J, (∏ I ∈ p.1, g I) * ∏ I ∈ p.2, g I := by
    unfold pares
    rw [Finset.sum_product]
    unfold suma
    simp_rw [sum_mul,mul_sum]
  simp_rw [hp]
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨J,R,T⟩ hp'
    obtain ⟨hj,hp''⟩ := mem_sigma.mp hp'
    obtain ⟨hr,ht⟩ := mem_product.mp hp''
    apply perteneceTodas
    intro I hi
    rcases mem_union.mp hi with h | h
    · exact ⟨(deTodas (mem_filter.mp hr).1 h).1.trans (deRaiz hj).1,
        (deTodas (mem_filter.mp hr).1 h).2⟩
    exact ⟨(deTodas ht h).1.trans sdiff_subset,(deTodas ht h).2⟩
  · rintro ⟨J,R,T⟩ hp' ⟨K,U,S⟩ hq he
    obtain ⟨hj,hp''⟩ := mem_sigma.mp hp'
    obtain ⟨hr,ht⟩ := mem_product.mp hp''
    obtain ⟨hk,hq'⟩ := mem_sigma.mp hq
    obtain ⟨hu,hs⟩ := mem_product.mp hq'
    change R ∪ T = U ∪ S at he
    have e : J = K := Subset.antisymm (contenido hj hk hr hu hs (subset_union_left.trans he.le))
      (contenido hk hj hu hr ht (subset_union_left.trans he.ge))
    subst K
    obtain ⟨h₁,h₂⟩ := deshace (mem_filter.mp hr).1 ht (mem_filter.mp hu).1 hs he
    obtain ⟨h₃,h₄⟩ := deshace (mem_filter.mp hu).1 hs (mem_filter.mp hr).1 ht he.symm
    have er : R = U := Subset.antisymm h₁ h₃
    have et : T = S := Subset.antisymm h₂ h₄
    rw [er,et]
  · intro S hs
    obtain ⟨J,hj,R,hr,T,ht,he⟩ := corta hs hx
    exact ⟨⟨J,R,T⟩,mem_sigma.mpr ⟨hj,mem_product.mpr ⟨hr,ht⟩⟩,he⟩
  · rintro ⟨J,R,T⟩ hp'
    obtain ⟨hr,ht⟩ := mem_product.mp (mem_sigma.mp hp').2
    exact (prod_union (separa (mem_filter.mp hr).1 ht)).symm

/-- La inversión aditiva del logaritmo separa las contribuciones de un
vértice y las de los enlaces. El término vacío vale cero porque P ∅ = 1. -/
theorem logaritmo (P : Finset κ → ℝ) (h0 : P ∅ = 1) (H : Finset κ) :
    Real.log (P H) = (∑ i ∈ H, Real.log (P {i})) +
      ∑ I ∈ lazos H, diferenciaActiva (fun J => Real.log (P J)) I := by
  let f := fun J => Real.log (P J)
  have h1 (i : κ) : diferenciaActiva f {i} = Real.log (P {i}) := by
    rw [show ({i} : Finset κ) = insert i ∅ by rfl,
      ReinasRamas.Perdidas.diferenciaInserta (not_mem_empty i)]
    simp [diferenciaActiva,f,h0]
  have h2 : ∑ I ∈ H.powerset with ¬ 2 ≤ I.card, diferenciaActiva f I =
      ∑ i ∈ H, Real.log (P {i}) := by
    let L := H.powerset.filter (fun I => ¬ 2 ≤ I.card)
    have hn : (∅ : Finset κ) ∈ L := by simp [L]
    change ∑ I ∈ L, _ = _
    rw [← add_sum_erase L (diferenciaActiva f) hn,show diferenciaActiva f ∅ = 0 by
      simp [diferenciaActiva,f,h0],zero_add]
    symm
    refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ (fun i _ => (h1 i).symm)
    · intro i hi
      simp [L,hi]
    · intro i _ j _ hij
      simpa using hij
    · intro I hI
      obtain ⟨hne,h⟩ := mem_erase.mp hI
      obtain ⟨hsub,hlt⟩ := mem_filter.mp h
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show I.card = 1 from by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        omega)
      exact ⟨i,mem_powerset.mp hsub (mem_singleton_self _),rfl⟩
  rw [← h2,add_comm]
  exact (invierteActiva f H).symm.trans
    (sum_filter_add_sum_filter_not H.powerset (fun I => 2 ≤ I.card) (diferenciaActiva f)).symm

def enlacesP (P : Finset κ → ℝ) (I : Finset κ) :=
  Real.exp (diferenciaActiva (fun J => Real.log (P J)) I) - 1

theorem expande (P : Finset κ → ℝ) (h0 : P ∅ = 1) (hp : ∀ J ⊆ H, 0 < P J) :
    P H = (∏ i ∈ H, P {i}) * suma (enlacesP P) (todas H) := by
  have h := congrArg Real.exp (logaritmo P h0 H)
  rw [Real.exp_log (hp H (Subset.refl _)),Real.exp_add,Real.exp_sum,Real.exp_sum] at h
  refine h.trans (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun i hi => Real.exp_log (hp {i} (singleton_subset_iff.mpr hi))
  unfold suma todas
  rw [← prod_add_one]
  exact prod_congr rfl fun I _ => (sub_add_cancel _ _).symm

/-- En ausencia de vértices, la única familia de enlaces es la vacía.
La definición de conexión por cortes no impone ninguna condición. -/
theorem sinVertices (g : Finset κ → ℝ) :
    suma g (todas ∅) = 1 ∧ suma g (unidas ∅) = 1 := by
  have hl : lazos (∅ : Finset κ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro I hI
    obtain ⟨hsub,hcard⟩ := mem_filter.mp hI
    have e := Subset.antisymm (mem_powerset.mp hsub) (empty_subset _)
    rw [e,card_empty] at hcard
    omega
  have he : todas (∅ : Finset κ) = {∅} := by rw [todas,hl,powerset_empty]
  have hc : Bosque.conexa (Hiper.comun id (∅ : Finset (Finset κ))) ∅ := by
    intro T h _ hn
    exact (hn (Subset.antisymm h (empty_subset _))).elim
  have hu : unidas (∅ : Finset κ) = {∅} := by
    unfold unidas
    rw [he]
    refine Subset.antisymm (filter_subset _ _) (singleton_subset_iff.mpr ?_)
    exact mem_filter.mpr ⟨mem_singleton_self _,hc⟩
  simp [suma,he,hu]


end Redes

section Partes
variable {κ : Type} {A B x : Finset κ} {D : κ → κ → Prop}
    {H J K T : Finset (Finset κ)} {f v : Finset κ → ℝ}

def partes (D : κ → κ → Prop) (A B : Finset κ) :=
  (lista A).powerset.filter fun T => unionDe T = B ∧ vale (choque D) T

theorem momento (hf : ∀ S ⊆ A, valor D v (lista A) S = f S) (hb : B ⊆ A) :
    diferenciaActiva f B = ∑ T ∈ partes D A B, ∏ W ∈ T, v W := by
  have h : diferenciaActiva f B = diferenciaActiva (valor D v (lista A)) B := by
    refine sum_congr rfl fun S hs => ?_
    rw [hf S ((mem_powerset.mp hs).trans hb)]
  rw [h,coef,partes,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases he : unionDe T = B
  · by_cases hl : vale (choque D) T <;> simp [he,hl,prodPeso,legal]
  simp [he]

theorem crece (hj : J ⊆ H) : unionDe J ⊆ unionDe H := by
  intro i hi
  obtain ⟨I,hI,hii⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨I,hj hI,hii⟩

theorem divide (hj : J ⊆ H) : unionDe J ∪ unionDe (H \ J) = unionDe H := by
  refine Subset.antisymm (union_subset (crece hj) (crece sdiff_subset)) ?_
  intro i hi
  obtain ⟨I,hI,hii⟩ := mem_biUnion.mp hi
  by_cases h : I ∈ J
  · exact mem_union_left _ (mem_biUnion.mpr ⟨I,h,hii⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨I,mem_sdiff.mpr ⟨hI,h⟩,hii⟩)

theorem noCruza (hl : vale (choque D) H) (hj : J ⊆ H) :
    ¬ choque D (unionDe J) (unionDe (H \ J)) := by
  rintro ⟨i,hi,j,hj',hd⟩
  obtain ⟨X,hx,hi'⟩ := mem_biUnion.mp hi
  obtain ⟨Y,hy,hj''⟩ := mem_biUnion.mp hj'
  obtain ⟨hyH,hyJ⟩ := mem_sdiff.mp hy
  exact hl X (hj hx) Y hyH (fun e => hyJ (e ▸ hx)) ⟨i,hi',j,hj'',hd⟩

theorem enUnion (hx : x ∈ H) : x ⊆ unionDe H :=
  fun _ hi => mem_biUnion.mpr ⟨x,hx,hi⟩

theorem refleja (hr : Reflexive D) (hl : vale (choque D) H)
    (hn : ∀ X ∈ H, X.Nonempty) (hj : J ⊆ H) (hk : K ⊆ H)
    (he : unionDe J ⊆ unionDe K) : J ⊆ K := by
  intro X hx
  obtain ⟨i,hi⟩ := hn X (hj hx)
  obtain ⟨Y,hy,hi'⟩ := mem_biUnion.mp (he (enUnion hx hi))
  by_cases e : X = Y
  · exact e.symm ▸ hy
  exact (hl X (hj hx) Y (hk hy) e ⟨i,hi,i,hi',hr i⟩).elim

theorem incorpora (hr : Reflexive D) (hy : Symmetric D)
    (hl : vale (choque D) H) (ha : unionDe H ⊆ A) (hn : x.Nonempty)
    (hj : J ∈ conRaiz H x) (ht : T ∈ partes D A (unionDe (H \ J))) :
    unionDe J ∉ T ∧ insert (unionDe J) T ∈ partes D A (unionDe H) := by
  obtain ⟨hJ,hx⟩ := deRaiz hj
  obtain ⟨hs,he,hv⟩ := mem_filter.mp ht
  have hne := hn.mono (enUnion hx)
  have hc (B) (hb : B ∈ T) : ¬ choque D (unionDe J) B := by
    rintro ⟨i,hi,j,hj',hij⟩
    exact noCruza hl hJ ⟨i,hi,j,(cubre.mp he.le B hb) hj',hij⟩
  have hno : unionDe J ∉ T := by
    obtain ⟨i,hi⟩ := hne
    exact fun h => hc _ h ⟨i,hi,i,hi,hr i⟩
  refine ⟨hno,mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
    (pertenece.mpr ⟨hne,(crece hJ).trans ha⟩) (mem_powerset.mp hs)),?_,?_⟩⟩
  · have he' : unionDe (insert (unionDe J) T) = unionDe J ∪ unionDe T := by simp [unionDe]
    rw [he',he,divide hJ]
  intro B hb C hc' hne'
  rcases mem_insert.mp hb with rfl | h₁ <;> rcases mem_insert.mp hc' with rfl | h₂
  · exact (hne' rfl).elim
  · exact hc _ h₂
  · exact fun h => hc _ h₁ (Factores.simetria hy h)
  exact hv _ h₁ _ h₂ hne'

theorem extrae (hr : Reflexive D) (hl : vale (choque D) H)
    (hn : ∀ X ∈ H, X.Nonempty) (hc : ∀ X ∈ H, Bosque.conexa D X)
    (hx : x ∈ H) (ht : T ∈ partes D A (unionDe H)) :
    ∃ J ∈ conRaiz H x, ∃ R ∈ partes D A (unionDe (H \ J)), insert (unionDe J) R = T := by
  obtain ⟨hs,he,hv⟩ := mem_filter.mp ht
  have todo (X) (hX : X ∈ H) : ∃ Y ∈ T, X ⊆ Y :=
    Doble.entera ((enUnion hX).trans he.ge) (hn X hX) (hc X hX) hv
  obtain ⟨B,hb,hxb⟩ := todo x hx
  let J := H.filter fun X => X ⊆ B
  have hJ : J ⊆ H := filter_subset _ _
  have hB : unionDe J = B := by
    refine Subset.antisymm (cubre.mpr fun X hX => (mem_filter.mp hX).2) ?_
    intro i hi
    obtain ⟨X,hX,hi'⟩ := mem_biUnion.mp (he.le (enUnion hb hi))
    obtain ⟨Y,hY,hXY⟩ := todo X hX
    have e : Y = B := Classical.byContradiction fun h =>
      hv Y hY B hb h ⟨i,hXY hi',i,hi,hr i⟩
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,e ▸ hXY⟩,hi'⟩
  refine ⟨J,entraRaiz hJ (mem_filter.mpr ⟨hx,hxb⟩),T.erase B,
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)),?_,
      fun _ h _ h' => hv _ (mem_erase.mp h).2 _ (mem_erase.mp h').2⟩,?_⟩
  · have hd := Doble.separados hr (noCruza hl hJ)
    rw [hB] at hd
    have hd' : Disjoint B (unionDe (T.erase B)) := by
      apply disjoint_left.mpr
      intro i hi h
      obtain ⟨X,hX,hi'⟩ := mem_biUnion.mp h
      exact hv X (mem_erase.mp hX).2 B hb (mem_erase.mp hX).1 ⟨i,hi',i,hi,hr i⟩
    have hcov : B ∪ unionDe (T.erase B) = B ∪ unionDe (H \ J) := by
      calc
        _ = unionDe (insert B (T.erase B)) := by simp [unionDe]
        _ = unionDe H := by rw [insert_erase hb,he]
        _ = _ := by
          conv => rhs; lhs; rw [← hB]
          exact (divide hJ).symm
    ext i
    by_cases hi : i ∈ B
    · exact iff_of_false (disjoint_left.mp hd' hi) (disjoint_left.mp hd hi)
    have hi' := Finset.ext_iff.mp hcov i
    simpa [hi] using hi'
  rw [hB,insert_erase hb]

/-- El bloque de la raíz en el coeficiente de activación contiene
exactamente una subfamilia de las componentes de H. -/
theorem porBloque (hr : Reflexive D) (hy : Symmetric D) (hl : vale (choque D) H)
    (ha : unionDe H ⊆ A) (hn : ∀ X ∈ H, X.Nonempty) (hc : ∀ X ∈ H, Bosque.conexa D X)
    (hf : ∀ S ⊆ A, valor D v (lista A) S = f S) (hx : x ∈ H) :
    diferenciaActiva f (unionDe H) =
      ∑ J ∈ conRaiz H x, v (unionDe J) * diferenciaActiva f (unionDe (H \ J)) := by
  have eq (J) : v (unionDe J) * diferenciaActiva f (unionDe (H \ J)) =
      ∑ R ∈ partes D A (unionDe (H \ J)), v (unionDe J) * ∏ W ∈ R, v W := by
    rw [momento hf ((crece sdiff_subset).trans ha),mul_sum]
  rw [momento hf ha]
  simp_rw [eq]
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => insert (unionDe p.1) p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hj,ht⟩ := mem_sigma.mp hp
    exact (incorpora hr hy hl ha (hn _ hx) hj ht).2
  · rintro ⟨J,R⟩ hp ⟨K,S⟩ hq he
    obtain ⟨hj,ht⟩ := mem_sigma.mp hp
    obtain ⟨hk,hs⟩ := mem_sigma.mp hq
    obtain ⟨hJ,hxj⟩ := deRaiz hj
    obtain ⟨hK,hxk⟩ := deRaiz hk
    obtain ⟨hnR,hR⟩ := incorpora hr hy hl ha (hn _ hx) hj ht
    obtain ⟨hnS,_⟩ := incorpora hr hy hl ha (hn _ hx) hk hs
    change insert (unionDe J) R = insert (unionDe K) S at he
    obtain ⟨i,hi⟩ := hn _ hx
    have he' : unionDe J = unionDe K := Classical.byContradiction fun h =>
      (mem_filter.mp hR).2.2 _ (mem_insert_self _ _) _
        (show unionDe K ∈ insert (unionDe J) R by rw [he]; exact mem_insert_self _ _) h
        ⟨i,enUnion hxj hi,i,enUnion hxk hi,hr i⟩
    have e : J = K := Subset.antisymm (refleja hr hl hn hJ hK he'.le) (refleja hr hl hn hK hJ he'.ge)
    subst K
    change unionDe J ∉ R at hnR
    change unionDe J ∉ S at hnS
    have e' : (insert (unionDe J) R).erase (unionDe J) =
        (insert (unionDe J) S).erase (unionDe J) :=
      congrArg (fun X : Finset (Finset κ) => X.erase (unionDe J)) he
    rw [erase_insert hnR,erase_insert hnS] at e'
    rw [e']
  · intro T ht
    obtain ⟨J,hj,R,hR,he⟩ := extrae hr hl hn hc hx ht
    exact ⟨⟨J,R⟩,mem_sigma.mpr ⟨hj,hR⟩,he⟩
  · intro p hp
    obtain ⟨hj,ht⟩ := mem_sigma.mp hp
    exact (prod_insert (incorpora hr hy hl ha (hn _ hx) hj ht).1).symm

/-- Un término que satisface la misma recurrencia por raíz queda fijado
por las familias estrictamente menores, pues la masa vacía es uno. -/
theorem determina {ι : Type} [DecidableEq ι] {F G W : Finset ι → ℝ} {E : Finset ι}
    (h0 : F ∅ = 1)
    (hG : ∀ K ⊆ E, ∀ i ∈ K, F K = ∑ J ∈ conRaiz K i, G J * F (K \ J))
    (hW : ∀ K ⊆ E, ∀ i ∈ K, F K = ∑ J ∈ conRaiz K i, W J * F (K \ J))
    (hn : E.Nonempty) : G E = W E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    obtain ⟨x,hx⟩ := hn
    have hh := (hG E (Subset.refl _) x hx).symm.trans (hW E (Subset.refl _) x hx)
    have hE : E ∈ conRaiz E x := entraRaiz (Subset.refl _) hx
    rw [← add_sum_erase _ _ hE,← add_sum_erase _ (fun J => W J * F (E \ J)) hE,
      Finset.sdiff_self,h0,mul_one,mul_one] at hh
    have he : ∑ J ∈ (conRaiz E x).erase E, G J * F (E \ J) =
        ∑ J ∈ (conRaiz E x).erase E, W J * F (E \ J) := by
      apply sum_congr rfl
      intro J hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      obtain ⟨hsub,hxj⟩ := deRaiz hj'
      rw [ih J (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
        (fun K hK => hG K (hK.trans hsub)) (fun K hK => hW K (hK.trans hsub)) ⟨x,hxj⟩]
    rw [he] at hh
    exact add_right_cancel hh

variable {D₀ : κ → κ → Prop} {P : Finset κ → ℝ}

def actividad (D₀ : κ → κ → Prop) (P : Finset κ → ℝ) (J : Finset (Finset κ)) :=
  diferenciaActiva (legal D₀) (unionDe J) * (∏ V ∈ J, P V) *
    suma (enlacesP (fun I => P (unionDe I))) (unidas J)

/-- Identidad de la actividad para cualquier familia no vacía. El
coeficiente v ∅ queda fuera de la representación por bloques no vacíos.
La masa de la familia vacía sí interviene en la recurrencia. -/
theorem redes (hr : Reflexive D) (hy : Symmetric D) (hy₀ : Symmetric D₀)
    (hd : ∀ i j, D₀ i j → D i j) (hl : vale (choque D) H)
    (ha : unionDe H ⊆ A) (hn : ∀ X ∈ H, X.Nonempty) (hc : ∀ X ∈ H, Bosque.conexa D X)
    (hf : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hP : ∀ S, diferenciaActiva f S = diferenciaActiva (legal D₀) S * P S)
    (h0 : P ∅ = 1) (hp : ∀ J ⊆ H, 0 < P (unionDe J)) (hne : H.Nonempty) :
    v (unionDe H) = actividad D₀ P H := by
  let Q := fun J : Finset (Finset κ) => P (unionDe J)
  let g := enlacesP Q
  let f₀ := fun J => diferenciaActiva (legal D₀) (unionDe J)
  have hQ : Q ∅ = 1 := by simp [Q,unionDe,h0]
  have form (J) (hj : J ⊆ H) : diferenciaActiva f (unionDe J) =
      f₀ J * (∏ V ∈ J, P V) * suma g (todas J) := by
    have e := expande Q hQ (H:=J) (fun I hi => hp I (hi.trans hj))
    have e' : (∏ V ∈ J, Q {V}) = (∏ V ∈ J, P V) := by simp [Q,unionDe]
    rw [e'] at e
    rw [hP,mul_assoc]
    exact congrArg (fun y => f₀ J * y) e
  have sub (K) (hk : K ⊆ H) : vale (choque D) K :=
    fun X hX Y hY => hl X (hk hX) Y (hk hY)
  refine determina (F:=fun J => diferenciaActiva f (unionDe J))
    (G:=fun J => v (unionDe J)) (W:=actividad D₀ P) ?_ ?_ ?_ hne
  · change diferenciaActiva f (unionDe (∅ : Finset (Finset κ))) = 1
    rw [hP]
    simp [unionDe,diferenciaActiva,h0,Oblicuas.vacio]
  · intro K hK i hi
    exact porBloque hr hy (sub K hK) ((crece hK).trans ha)
      (fun X hX => hn X (hK hX)) (fun X hX => hc X (hK hX)) hf hi
  intro K hK i hi
  have hrz := porRaiz g hi
  rw [Subsingleton.elim (α:=DecidableEq (Finset κ))
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq (Finset κ))] at hrz
  change diferenciaActiva f (unionDe K) =
    ∑ J ∈ conRaiz K i, actividad D₀ P J * diferenciaActiva f (unionDe (K \ J))
  rw [form K hK,hrz,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hsub := (deRaiz hJ).1
  have hx := noCruza (sub K hK) hsub
  have hx' : ¬ choque D₀ (unionDe J) (unionDe (K \ J)) := by
    rintro ⟨i,hi',j,hj',h⟩
    exact hx ⟨i,hi',j,hj',hd i j h⟩
  have ef : f₀ K = f₀ J * f₀ (K \ J) := by
    unfold f₀
    rw [← Doble.separaLegal hy₀ (Doble.separados hr hx) hx',divide hsub]
  have ew : (∏ V ∈ K, P V) = (∏ V ∈ J, P V) * ∏ V ∈ K \ J, P V :=
    (prod_sdiff (f:=P) hsub).symm.trans (mul_comm _ _)
  rw [form (K \ J) (sdiff_subset.trans hK),ef,ew]
  change _ = (f₀ J * (∏ V ∈ J, P V) * suma g (unidas J)) * _
  ring

end Partes

section Mascara
open Local (Sitio Cotas)
open ReinasTerna ReinasNexos.Mezcla
variable {s : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P : Finset (Sitio s) → ℝ} {C K α L ζ σ : ℝ}
    {u v : Fin s → ℝ}

/-- La única positividad que se necesita para la identidad de las redes
proviene de la ley relativa en la máscara de equilibrio. -/
theorem fisica (h : Cotas A D M P C K α) (hy : Symmetric D)
    (hL : Relativa.Ley M P L C) (eq : Escala.Equilibrio A C σ M u v)
    (hz : 2*L*ζ ≤ 1) : Logaritmos.Redes A D M P ζ := by
  intro w hw U hU hu H hh hn he hs
  have hsub := (Factores.pertenece.mp (Radio.dentro A ζ hU)).2
  have hp := hL.pos
  have ht := hL.tam
  have hejes := hu.2.2.1
  have hsmall : 2*L*U.card < (s:ℝ) := by
    refine (mul_lt_mul_of_pos_left (mem_filter.mp hU).2 (by positivity : 0 < 2*L)).trans_le ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left ht.le hz
  have hpos (J) (hj : J ⊆ H) : 0 < P (J.biUnion id) := by
    have hj' : J.biUnion id ⊆ U := by
      rw [← he]
      intro x hx
      obtain ⟨V,hv,hx'⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨V,hj hv,hx'⟩
    have hlt := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hj') :
      ((J.biUnion id).card:ℝ) ≤ U.card) hp.le
    exact Relativa.enMascara hL (DosGrupos.restringe hejes hj')
      (by linarith only [hlt,hsmall,ht]) (hj'.trans hsub) eq
  have hd (i j : Sitio s) (hij : D i j) : Vecinos.incompatible D i j := Or.inr (Or.inr hij)
  have hl : vale (choque (Vecinos.incompatible D)) H :=
    fun _ hX _ hY hne => (Pago.libre hs hX hY hne (by rw [he]; exact hejes)).2
  have heq (J : Finset (Finset (Sitio s))) : unionDe J = J.biUnion id := by
    ext i
    simp [unionDe]
  have ha : unionDe H ⊆ A := (heq H).le.trans (he.le.trans hsub)
  have hne (X) (hX : X ∈ H) : X.Nonempty := by
    have := (mem_filter.mp (hh hX)).2.1
    exact card_pos.mp (by omega)
  have hc (X) (hX : X ∈ H) := Conexas.amplia (mem_filter.mp (hh hX)).2.2
  have hpos' (J) (hj : J ⊆ H) : 0 < P (unionDe J) := by
    rw [heq J]
    exact hpos J hj
  have hh' := redes (D:=Vecinos.incompatible D) (D₀:=D) (H:=H) (P:=P)
    (fun _ => Or.inl rfl) (Vecinos.simetria hy) hy hd hl ha hne hc hw
    (h.activacion _ (Oblicuas.vacio D)).2 hL.inicio hpos' (card_pos.mp (by omega))
  have hp' : (fun I => P (unionDe I)) =
      (fun I : Finset (Finset (Sitio s)) => P (I.biUnion id)) :=
    funext fun I => congrArg P (heq I)
  unfold actividad at hh'
  rw [hp',heq H,he] at hh'
  exact hh'

end Mascara
end
end ReinasRetorno.Enlaces

