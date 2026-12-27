import ReinasEmpareja

/-! Redes marcadas de dos sitios y grado auxiliar uno.
El recuento de puertos libres se hace con los tramos abiertos. La
restricción posterior a cuatro perfiles se hace tras comprimir. -/
namespace ReinasNexos.Nudos
open Finset ReinasCoste ReinasCorrespondencia ReinasExtraccion ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
variable {D : Diagrama}

private theorem hayMarca (hm : D.marca ≠ none) : Puerto.marca ∈ D.Puertos := by
  rw [marca_mem]
  cases h : D.marca <;> simp_all

section
variable (A : Ficha D)

/-- En caso de igualdad, cada arista ocupada aporta sus dos extremos,
y entre ellos tiene un único tramo de campo. -/
theorem extremosLlenos (hv : D.Valido) (he : (extremos A).card = 2 * paresElementales A) :
    (∀ p ∈ extremos A, D.par p ∈ extremos A) ∧
      ∀ p ∈ ocupados A, longitud (A.cadena p) = 0 := by
  have hs : extremos A ⊆ ocupados A ∪ (ocupados A).image D.par := by
    intro p hp
    obtain ⟨hp,ht,ha⟩ := mem_filter.mp hp
    obtain ⟨hp',hi,hn,hf⟩ := v_par hv hp
    by_cases ho : p.orden < (D.par p).orden
    · rw [if_pos ho] at ha
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,ht,ho⟩,⟨0,ha⟩⟩)
    · rw [if_neg ho] at ha
      have ho' : (D.par p).orden < (D.par (D.par p)).orden := by
        rw [hi]
        have : p.orden ≠ (D.par p).orden := fun e => hn (orden_inj e).symm
        omega
      exact mem_union_right _ (mem_image.mpr ⟨D.par p,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hp',hf.trans ht,ho'⟩,⟨_,ha⟩⟩,hi⟩)
  have hu := card_union_le (ocupados A) ((ocupados A).image D.par)
  have hi := card_image_le (s := ocupados A) (f := D.par)
  have ho := ocupadosLe A
  have hx := card_le_card hs
  have eq := eq_of_subset_of_card_le hs (by omega)
  constructor
  · intro p hp
    rw [eq] at hp ⊢
    rcases mem_union.mp hp with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      rw [(v_par hv (mem_filter.mp (mem_filter.mp hq).1).1).2.1]
      exact mem_union_left _ hq
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨_,hinv,_,ht⟩ := v_par hv h₁
    have hi₀ : p ∈ extremos A := by rw [eq]; exact mem_union_left _ hp
    have hi₁ : D.par p ∈ extremos A := by rw [eq]; exact mem_union_right _ (mem_image_of_mem _ hp)
    have h₀ := (mem_filter.mp hi₀).2.2
    have h₁' := (mem_filter.mp hi₁).2.2
    rw [if_pos h₃] at h₀
    rw [hinv,if_neg (not_lt.mpr h₃.le)] at h₁'
    by_contra hn
    have hc : 1 < (tramos (A.cadena p)).card := by
      have hu' : ({longitud (A.cadena p),0} : Finset ℕ) ⊆ tramos (A.cadena p) :=
        insert_subset h₁' (singleton_subset_iff.mpr h₀)
      simpa [hn] using card_le_card hu'
    have hlt : (∑ _ ∈ ocupados A, (1:ℕ)) <
        ∑ q ∈ ocupados A, (tramos (A.cadena q)).card :=
      sum_lt_sum (fun q hq => card_pos.mpr (mem_filter.mp hq).2) ⟨p,hp,hc⟩
    have hle : (∑ q ∈ ocupados A, (tramos (A.cadena q)).card) ≤ paresElementales A :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const,smul_eq_mul,mul_one] at hlt
    omega

/-- Si queda una libertad, los tres primeros puertos de los nudos
libres y la marca consumen todos los extremos disponibles. -/
theorem saturados (hv : D.Valido) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (hf : (libres A).card ≠ 0) :
    tresPuertos A ∪ marcaCampo A = extremos A ∪ marcaIdentidad A ∧
      (extremos A).card = 2 * paresElementales A := by
  have hm' := hayMarca hm
  have hmi := (marca_mem D).mp hm'
  have heb := xb_xd D
  rw [if_pos hmi] at heb
  have h1 : tresPuertos A ⊆ extremos A ∪ marcaIdentidad A := by
    intro p hp
    obtain ⟨⟨k,t⟩,hkt,rfl⟩ := mem_image.mp hp
    obtain ⟨hk,ht⟩ := mem_product.mp hkt
    obtain ⟨hk,ha⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk
    have ht' := lt_of_lt_of_le (mem_range.mp ht) (v_puertos hv hk')
    rcases ha t ht' with h | ⟨he,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨(nudo_mem D k t).mpr ⟨hk',ht'⟩,h⟩)
    · obtain ⟨_,hi,_,htp⟩ := v_par hv ((nudo_mem D k t).mpr ⟨hk',ht'⟩)
      rw [h] at hi htp
      have hn : Puerto.marca ∉ extremos A := by
        intro hx
        have hx' := (mem_filter.mp hx).2.1
        rw [htp,he] at hx'
        contradiction
      exact mem_union_right _ (by simp [marcaIdentidad,hm',hn,hi])
  have h2 : marcaCampo A ⊆ extremos A := by
    unfold marcaCampo
    split
    · exact singleton_subset_iff.mpr (by assumption)
    · exact empty_subset _
  have dis : Disjoint (tresPuertos A) (marcaCampo A) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨⟨k,t⟩,_,rfl⟩ := mem_image.mp hp
    unfold marcaCampo at h
    split at h <;> simp at h
  have hs : tresPuertos A ∪ marcaCampo A ⊆ extremos A ∪ marcaIdentidad A :=
    union_subset h1 (h2.trans subset_union_left)
  have h3 := card_le_card hs
  have h4 := card_union_le (extremos A) (marcaIdentidad A)
  have h5 := card_union_of_disjoint dis
  rw [tresPorLibre] at h5
  have h6 := extremosLe A hv
  have h7 := conservaMarca A
  have h8 := gradoSinTruncar A hv
  exact ⟨eq_of_subset_of_card_le hs (by omega),by omega⟩

private def bloque : Set Vertice :=
  {v | v = .marca ∨ ∃ k ∈ libres A, v = .nudo k}

private theorem dentro {p : Puerto} (hp : p ∈ tresPuertos A ∪ marcaCampo A) :
    p.vertice ∈ bloque A := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨⟨k,t⟩,hkt,rfl⟩ := mem_image.mp h
    obtain ⟨hk,_⟩ := mem_product.mp hkt
    exact Or.inr ⟨k,hk,rfl⟩
  · unfold marcaCampo at h
    split at h
    · rw [mem_singleton.mp h]
      exact Or.inl rfl
    · contradiction

/-- En una red conexa marcada de grado auxiliar uno, la presencia
de algún sitio (ordinario o absorbido) impide todo nudo libre. -/
theorem sinLibres (hv : D.Valido) (hc : D.Conexo) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (ha : 0 < reales A) : (libres A).card = 0 := by
  by_contra hf
  obtain ⟨hs,he⟩ := saturados A hv hm hg hf
  obtain ⟨hp,hz⟩ := extremosLlenos A hv he
  have deCampo (p) (h : p ∈ extremos A) : (D.par p).vertice ∈ bloque A :=
    dentro A (by rw [hs]; exact mem_union_left _ (hp p h))
  have closed : ∀ p ∈ D.Puertos, p.vertice ∈ bloque A → (D.par p).vertice ∈ bloque A := by
    intro p h ht
    cases p with
    | sitio i F => simp [bloque,Puerto.vertice] at ht
    | marca =>
      by_cases hx : Puerto.marca ∈ extremos A
      · exact deCampo _ hx
      · apply dentro A
        rw [hs]
        exact mem_union_right _ (by simp [marcaIdentidad,h,hx])
    | nudo k t =>
      have hk : k ∈ libres A := by simpa [bloque,Puerto.vertice] using ht
      rcases (mem_filter.mp hk).2 t ((nudo_mem D k t).mp h).2 with hx | ⟨_,hx⟩
      · exact deCampo _ (mem_filter.mpr ⟨h,hx⟩)
      · rw [hx]
        exact Or.inl rfl
  have allp := hc.2 (bloque A) closed ⟨.marca,hayMarca hm,Or.inl rfl⟩
  have q0 : D.q = 0 := by
    by_contra hn
    have hc' := v_card hv (i:=0) (by omega)
    obtain ⟨F,hF⟩ := card_pos.mp (show 0 < (D.dirs 0).card by omega)
    have := allp _ ((sitio_mem D 0 F).mpr ⟨by omega,hF⟩)
    simp [bloque,Puerto.vertice] at this
  have todos (p) (h : p ∈ D.Puertos) (ht : D.tipo p = .campo) (hn : p ≠ .marca) :
      p ∈ extremos A := by
    cases p with
    | sitio i F => have := ((sitio_mem D i F).mp h).1; omega
    | marca => contradiction
    | nudo k t =>
      have hk : k ∈ libres A := by simpa [bloque,Puerto.vertice] using allp _ h
      rcases (mem_filter.mp hk).2 t ((nudo_mem D k t).mp h).2 with hx | ⟨hx,_⟩
      · exact mem_filter.mpr ⟨h,hx⟩
      · rw [ht] at hx
        contradiction
  have l0 : longitudTotal A = 0 := by
    refine sum_eq_zero fun p h => hz p (mem_filter.mpr ⟨h,?_⟩)
    obtain ⟨hmem,ht,ho⟩ := mem_filter.mp h
    have h' : p ∈ extremos A := by
      by_cases hn : p = .marca
      · obtain ⟨hpar,hi,hn',ht'⟩ := v_par hv hmem
        rw [← hi]
        exact hp _ (todos _ hpar (ht'.trans ht) (by rwa [← hn]))
      · exact todos p hmem ht hn
    exact ⟨0,by simpa only [if_pos ho] using (mem_filter.mp h').2.2⟩
  simp [reales,q0,l0] at ha

end

section
variable (D : Diagrama)

/-- En la red comprimida se reservan los extremos de campo y,
si existe, el par de identidad que contiene la marca. -/
def reserva : Finset Puerto :=
  (D.Puertos.filter fun p => D.tipo p = .campo) ∪
    if D.tipo .marca = .identidad then {Puerto.marca,D.par .marca} else ∅

/-- Contactos de identidad posibles entre nudos y sitios ordinarios.
La familia del nudo determina el puerto en cada sitio. -/
def contactos : Finset Puerto :=
  (range D.q ×ˢ range D.m).image fun x => Puerto.sitio x.1 (D.fam x.2)

/-- Tres puertos por nudo y el puerto de la marca. -/
def cuenta : Finset Puerto :=
  insert Puerto.marca ((range D.m ×ˢ range 3).image fun x => Puerto.nudo x.1 x.2)

theorem cardContactos : (contactos D).card ≤ D.q * D.m := by
  unfold contactos
  exact card_image_le.trans (by rw [card_product,card_range,card_range])

theorem cardCuenta : (cuenta D).card = 3 * D.m + 1 := by
  have hi : Function.Injective (fun x : ℕ × ℕ => Puerto.nudo x.1 x.2) :=
    fun _ _ h => Prod.ext (Puerto.nudo.inj h).1 (Puerto.nudo.inj h).2
  rw [cuenta,card_insert_of_not_mem (by simp),card_image_of_injective _ hi,card_product,
    card_range,card_range,Nat.mul_comm D.m 3]

end

theorem cardReserva (hv : D.Valido) (hm : D.marca ≠ none) :
    (reserva D).card ≤ 2 * (D.k + D.xb) := by
  have hx := (marca_mem D).mp (hayMarca hm)
  have h1 := fn_campo hv
  unfold reserva Diagrama.xb
  by_cases ht : D.tipo .marca = .identidad
  · rw [if_pos ht,if_pos ⟨hx,ht⟩]
    have h2 := card_union_le (D.Puertos.filter fun p => D.tipo p = .campo)
      ({Puerto.marca,D.par .marca} : Finset Puerto)
    have h3 := card_insert_le Puerto.marca ({D.par .marca} : Finset Puerto)
    rw [card_singleton] at h3
    omega
  · simpa [ht] using h1

private theorem reservada {p} (hv : D.Valido) (hp : p ∈ D.Puertos) (hr : p ∉ reserva D) :
    D.tipo p = .identidad ∧ D.par p ≠ .marca := by
  cases ht : D.tipo p with
  | campo => exact (hr (mem_union_left _ (mem_filter.mpr ⟨hp,ht⟩))).elim
  | identidad =>
    refine ⟨rfl,?_⟩
    intro hn
    obtain ⟨_,hi,_,hf⟩ := v_par hv hp
    rw [hn] at hi hf
    exact hr (mem_union_right _ (by simp [hf,ht,hi]))

theorem cubreNudos (hv : D.Valido) (hm : D.marca ≠ none) :
    cuenta D ⊆ reserva D ∪ (contactos D).image D.par := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · cases ht : D.tipo .marca with
    | campo => exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hayMarca hm,ht⟩))
    | identidad => exact mem_union_left _ (mem_union_right _ (by simp [ht]))
  obtain ⟨⟨k,t⟩,hkt,rfl⟩ := mem_image.mp hp
  obtain ⟨hk,ht⟩ := mem_product.mp hkt
  have hk' := mem_range.mp hk
  have ht' := lt_of_lt_of_le (mem_range.mp ht) (v_puertos hv hk')
  have hmem := (nudo_mem D k t).mpr ⟨hk',ht'⟩
  by_cases hr : Puerto.nudo k t ∈ reserva D
  · exact mem_union_left _ hr
  obtain ⟨hi,hn⟩ := reservada hv hmem hr
  obtain ⟨hf,hno⟩ := v_ident hv hmem hi
  obtain ⟨hm',he,_,_⟩ := v_par hv hmem
  refine mem_union_right _ (mem_image.mpr ⟨_,?_,he⟩)
  cases h : D.par (.nudo k t) with
  | marca => contradiction
  | nudo l u => simp [h,Puerto.esNudo] at hno
  | sitio i F =>
    rw [h] at hf hm'
    have he' : F = D.fam k := hf
    exact mem_image.mpr ⟨(i,k),mem_product.mpr
      ⟨mem_range.mpr ((sitio_mem D i F).mp hm').1,hk⟩,by simp [he']⟩

/-- Un nudo utiliza a lo sumo una identidad por sitio. -/
theorem limite (hv : D.Valido) (hm : D.marca ≠ none) :
    3 * D.m + 1 ≤ 2 * (D.k + D.xb) + D.q * D.m := by
  have h := (card_le_card (cubreNudos hv hm)).trans (card_union_le _ _)
  rw [cardCuenta] at h
  exact h.trans (Nat.add_le_add (cardReserva hv hm) (card_image_le.trans (cardContactos D)))

/-- Con un único sitio ordinario, no hay identidades entre puertos
ordinarios. También los puertos de ese sitio tienen que cobrarse. -/
theorem limiteUno (hv : D.Valido) (hm : D.marca ≠ none) (hq : D.q = 1) :
    3 * D.m + 1 + (D.dirs 0).card ≤ 2 * (D.k + D.xb) + D.m + D.m := by
  let S := (D.dirs 0).image (Puerto.sitio 0)
  have hd : Disjoint (cuenta D) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    obtain ⟨F,_,rfl⟩ := mem_image.mp hs
    simp [cuenta] at hp
  have hs : S ⊆ reserva D ∪ contactos D := by
    intro p hp
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
    by_cases hr : Puerto.sitio 0 F ∈ reserva D
    · exact mem_union_left _ hr
    have hmem := (sitio_mem D 0 F).mpr ⟨by omega,hF⟩
    obtain ⟨hi,hn⟩ := reservada hv hmem hr
    obtain ⟨hm',_,hne,_⟩ := v_par hv hmem
    have hf := (v_ident hv hmem hi).1
    cases h : D.par (.sitio 0 F) with
    | marca => contradiction
    | nudo k t =>
      rw [h] at hf hm'
      have he : D.fam k = F := hf
      exact mem_union_right _ (mem_image.mpr ⟨(0,k),mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_range.mpr ((nudo_mem D k t).mp hm').1⟩,
        by simp [he]⟩)
    | sitio i G =>
      rw [h] at hf hm'
      have he : G = F := hf
      have := ((sitio_mem D i G).mp hm').1
      exact (hne (by rw [h,he,show i = 0 by omega])).elim
  have hu : cuenta D ∪ S ⊆ (reserva D ∪ (contactos D).image D.par) ∪ contactos D := by
    refine union_subset ((cubreNudos hv hm).trans subset_union_left) (hs.trans ?_)
    exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have h := (card_le_card hu).trans (card_union_le _ _)
  have hS : S.card = (D.dirs 0).card :=
    card_image_of_injective _ (fun _ _ h => (Puerto.sitio.inj h).2)
  rw [card_union_of_disjoint hd,cardCuenta,hS] at h
  have hj := card_union_le (reserva D) ((contactos D).image D.par)
  have hk := card_image_le (s := contactos D) (f := D.par)
  have hc := cardContactos D
  rw [hq,one_mul] at hc
  have hr := cardReserva hv hm
  omega

/-- Perfiles posibles (sitios ordinarios, nudos) en la parte marcada.
Los restantes sitios, hasta dos, están dentro de aristas. -/
def perfil (D : Diagrama) : Prop :=
  (D.q = 0 ∧ D.m = 1) ∨ (D.q = 1 ∧ D.m = 0) ∨
    (D.q = 2 ∧ D.m = 0) ∨ (D.q = 2 ∧ D.m = 1)

theorem clasifica (A : Ficha D) (hv : D.Valido) (hc : D.Conexo) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) :
    (libres A).card = 0 ∧ paresElementales A + (marcaIdentidad A).card = 1 ∧
    D.k + D.xb + D.q ≤ 3 ∧ perfil D := by
  have hf := sinLibres A hv hc hm hg (by omega)
  have h1 := (gradoSinTruncar A hv).1
  have h2 := (puenteGrados A).2.2
  have h3 := Marca.conservaIdentidad A
  have h4 := limite hv hm
  unfold reales at ha
  refine ⟨hf,by omega,by omega,?_⟩
  unfold perfil
  rcases (show D.q = 0 ∨ D.q = 1 ∨ D.q = 2 by omega) with hq | hq | hq
  · rw [hq,zero_mul] at h4
    obtain ⟨hmem,_,hn,_⟩ := v_par hv (hayMarca hm)
    cases h : D.par .marca with
    | marca => contradiction
    | sitio i F =>
      rw [h] at hmem
      have := ((sitio_mem D i F).mp hmem).1
      omega
    | nudo k t =>
      rw [h] at hmem
      have := ((nudo_mem D k t).mp hmem).1
      omega
  · have h5 := limiteUno hv hm hq
    have h6 := v_card hv (i:=0) (by omega)
    omega
  · rw [hq] at h4
    omega

/-- A dos sitios ordinarios todas las ecuaciones son combinaciones
de las dos diferencias de coordenadas. En la igualdad ambas se imponen. -/
theorem rangoDos (hq : D.q = 2) :
    D.rango ≤ 2 ∧ (D.rango = 2 → ∀ i j, D.Mismo i j) := by
  let a : Fin D.q := ⟨0,by omega⟩
  let b : Fin D.q := ⟨1,by omega⟩
  have cub (i : Fin D.q) : i = a ∨ i = b := by
    have hi := i.isLt
    simp only [Fin.ext_iff,a,b]
    omega
  have hle := span_dos D a b cub
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_range_le_card (R := ℝ) ![dif D 0 a b, dif D 1 a b]
  simp only [Fintype.card_fin, Set.finrank] at h2
  refine ⟨h1.trans h2,?_⟩
  intro hr i j
  have he := Submodule.eq_of_le_of_finrank_le hle (h2.trans hr.ge)
  have h : D.Mismo a b := by
    unfold Diagrama.Mismo
    rw [he]
    exact ⟨Submodule.subset_span ⟨0,rfl⟩,Submodule.subset_span ⟨1,rfl⟩⟩
  rcases cub i with rfl | rfl <;> rcases cub j with rfl | rfl
  · exact mismo_refl D _
  · exact h
  · exact mismo_symm h
  · exact mismo_refl D _

/-- Tanto con marca como en vacío, si hay algún sitio ordinario
se alcanzan a la vez las tres cotas al comprimir los tramos. -/
theorem pagosOrdinarios (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) (hq : 0 < D.q) :
    D.coste = 1 ∧ (libres A).card = D.f ∧ D.xb = (marcaIdentidad A).card ∧
      D.k = paresElementales A + longitudTotal A ∧
      (D.q = 2 → D.rango = 2 ∧ ∀ i j, D.Mismo i j) := by
  have hk := (puenteGrados A).2.2
  have hf := Vacio.libresLe A hv
  have hb := Marca.conservaIdentidad A
  have hp := (gradoSinTruncar A hv).1
  have hj := Marca.costePositivo A hv hc hg
  have hcoste : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
  unfold reales at ha
  rcases (show D.q = 1 ∨ D.q = 2 by omega) with h | h
  · have hr := ReinasRamas.Primera.rangoUno (D:=D) (by omega)
    exact ⟨by omega,by omega,by omega,by omega,fun h' => by omega⟩
  · obtain ⟨hr,hh⟩ := rangoDos h
    exact ⟨by omega,by omega,by omega,by omega,fun _ => ⟨by omega,hh (by omega)⟩⟩

theorem costeOrdinarios (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) (hq : 0 < D.q) : D.coste = 1 :=
  (pagosOrdinarios A hv hc hg ha hq).1

/-- El coste queda fijado cuando hay al menos un sitio ordinario.
En el perfil con dos sitios, las identidades los hacen coincidir. -/
theorem ordinarios (A : Ficha D) (hv : D.Valido) (hc : D.Conexo) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) (hq : 0 < D.q) :
    D.coste = 1 ∧ D.f = 0 ∧ D.k + D.xb + D.q = 3 ∧
      (D.q = 1 → (D.dirs 0).card = 3) ∧ (D.q = 2 → D.rango = 2 ∧ ∀ i j, D.Mismo i j) := by
  obtain ⟨hl,hp,hk,_⟩ := clasifica A hv hc hm hg ha
  obtain ⟨hj,hf,hb,he,hr⟩ := pagosOrdinarios A hv hc hg ha hq
  unfold reales at ha
  refine ⟨hj,by omega,by omega,?_,hr⟩
  intro h
  have hu := limiteUno hv hm h
  have hd := v_card hv (i:=0) hq
  omega

/-- Con un sitio ordinario en la red marcada, el cuadrático está en
el lazo que une dos direcciones distintas del sitio mediante identidades. -/
theorem lazo (A : Ficha D) (hv : D.Valido) (hc : D.Conexo) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) (hq : D.q = 1) :
    D.m = 0 ∧ (D.dirs 0).card = 3 ∧
      ∃ F ∈ D.dirs 0, ∃ G ∈ D.dirs 0, F ≠ G ∧ Puerto.sitio 0 F ∈ enlaces D ∧
        D.par (.sitio 0 F) = .sitio 0 G ∧ longitud (A.cadena (.sitio 0 F)) = 1 ∧
        tramos (A.cadena (.sitio 0 F)) = ∅ := by
  obtain ⟨_,_,_,hp⟩ := clasifica A hv hc hm hg ha
  unfold perfil at hp
  have h0 : 0 < D.q := by omega
  have hn : D.m = 0 := by omega
  obtain ⟨_,_,hb,hk,_⟩ := pagosOrdinarios A hv hc hg ha h0
  have hd := (ordinarios A hv hc hm hg ha h0).2.2.2.1 hq
  have hl : longitudTotal A = 1 := by unfold reales at ha; omega
  obtain ⟨p,hp',hl',he⟩ := unica A hl
  have ht : tramos (A.cadena p) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨hmem,hcampo,ho⟩ := mem_filter.mp hp'
  obtain ⟨hmem',hi,he',hcampo'⟩ := v_par hv hmem
  have sitio (v : Puerto) (hv' : v ∈ D.Puertos) (hc' : D.tipo v = .campo)
      (hx : ¬ enCampo A v) : ∃ F ∈ D.dirs 0, v = .sitio 0 F := by
    cases v with
    | sitio i F =>
      obtain ⟨hi',hf⟩ := (sitio_mem D i F).mp hv'
      have h : i = 0 := by omega
      subst i
      exact ⟨F,hf,rfl⟩
    | nudo k t =>
      have := ((nudo_mem D k t).mp hv').1
      omega
    | marca =>
      have hno : Puerto.marca ∉ extremos A := fun h => hx (mem_filter.mp h).2
      simp [Diagrama.xb,hc',marcaIdentidad,hv',hno] at hb
  obtain ⟨F,hF,rfl⟩ := sitio p hmem hcampo (by simp [enCampo,ho,ht])
  obtain ⟨G,hG,hG'⟩ := sitio _ hmem' (hcampo'.trans hcampo)
    (by simp [enCampo,hi,not_lt.mpr ho.le,ht])
  exact ⟨hn,hd,F,hF,G,hG,fun h => he' (by rw [hG',h]),hp',hG',hl',ht⟩

/-- En el perfil sin sitio ordinario, el coste uno implica que el
único nudo es cúbico. -/
theorem cubico (hv : D.Valido) (hm : D.marca ≠ none) (hq : D.q = 0)
    (hn : D.m = 1) (hj : D.coste = 1) : D.puertos 0 = 3 := by
  have hr := ReinasRamas.Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  rw [Diagrama.coste] at hj
  have hu := cardReserva hv hm
  have h3 := v_puertos hv (κ:=0) (by omega)
  have hs : insert Puerto.marca ((range (D.puertos 0)).image (Puerto.nudo 0)) ⊆ reserva D := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · cases h : D.tipo .marca with
      | campo => exact mem_union_left _ (mem_filter.mpr ⟨hayMarca hm,h⟩)
      | identidad => exact mem_union_right _ (by simp [h])
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    have hmem := (nudo_mem D 0 t).mpr ⟨by omega,mem_range.mp ht⟩
    by_contra hx
    obtain ⟨hid,hno⟩ := reservada hv hmem hx
    have hnd := (v_ident hv hmem hid).2
    have hp' := (v_par hv hmem).1
    cases he : D.par (.nudo 0 t) with
    | marca => contradiction
    | nudo k u => simp [he,Puerto.esNudo] at hnd
    | sitio i F =>
      rw [he] at hp'
      have := ((sitio_mem D i F).mp hp').1
      omega
  have hc := card_le_card hs
  rw [card_insert_of_not_mem (by simp),card_image_of_injective _
    (fun _ _ h => (Puerto.nudo.inj h).2),card_range] at hc
  omega

/-- Con un solo par reservado, sus dos extremos son necesariamente
la marca y su compañero. -/
theorem parMarcado (hv : D.Valido) (hm : D.marca ≠ none) (hk : D.k + D.xb = 1) :
    reserva D = {Puerto.marca,D.par .marca} := by
  have hp := hayMarca hm
  obtain ⟨hpar,_,hne,ht⟩ := v_par hv hp
  symm
  apply eq_of_subset_of_card_le
  · cases he : D.tipo .marca with
    | identidad =>
      unfold reserva
      rw [if_pos he]
      exact subset_union_right
    | campo =>
      have hf := ht.trans he
      have hsub : ({Puerto.marca,D.par .marca} : Finset Puerto) ⊆
          D.Puertos.filter (fun p => D.tipo p = .campo) :=
        insert_subset (mem_filter.mpr ⟨hp,he⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hpar,hf⟩))
      exact hsub.trans subset_union_left
  · rw [card_insert_of_not_mem (by simp [Ne.symm hne]),card_singleton]
    have := cardReserva hv hm
    omega

private theorem resto (hv : D.Valido) (hm : D.marca ≠ none) (hk : D.k + D.xb = 1)
    {i : ℕ} {F : Fam} (hp : Puerto.sitio i F ∈ D.Puertos)
    (hne : D.par .marca ≠ .sitio i F) :
    D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) ≠ .marca :=
  reservada hv hp (by rw [parMarcado hv hm hk]; simp [Ne.symm hne])

private theorem alOtro (hv : D.Valido) (hm : D.marca ≠ none) (hq : D.q = 2)
    (hk : D.k + D.xb = 1) {i j : ℕ} (hi : i < D.q) (hj : j < D.q) (hne : i ≠ j)
    {F : Fam} (hF : F ∈ D.dirs i) (hex : D.par .marca ≠ .sitio i F)
    (hkn : ∀ k < D.m, D.fam k ≠ F) :
    F ∈ D.dirs j ∧ D.par (.sitio i F) = .sitio j F := by
  have hp := (sitio_mem D i F).mpr ⟨hi,hF⟩
  obtain ⟨ht,hno⟩ := resto hv hm hk hp hex
  have hf := (v_ident hv hp ht).1
  obtain ⟨hp',_,hn,_⟩ := v_par hv hp
  cases h : D.par (.sitio i F) with
  | marca => contradiction
  | nudo k t =>
    rw [h] at hp' hf
    exact (hkn k ((nudo_mem D k t).mp hp').1 hf).elim
  | sitio l G =>
    rw [h] at hp' hf hn
    obtain ⟨hl,hG⟩ := (sitio_mem D l G).mp hp'
    have he : G = F := hf
    have hli : l ≠ i := fun e => hn (by rw [e,he])
    have hlj : l = j := by omega
    exact ⟨by simpa only [hlj,he] using hG,by rw [hlj,he]⟩

/-- Dos sitios y ningún nudo. La marca ocupa la única dirección
adicional en el sitio cuártico. Las tres comunes son identidades. -/
theorem sinNudo (hv : D.Valido) (hm : D.marca ≠ none) (hq : D.q = 2)
    (hk : D.k + D.xb = 1) (hn : D.m = 0) :
    ∃ i < D.q, ∃ j < D.q, i ≠ j ∧ ∃ F, D.par .marca = .sitio i F ∧
      F ∉ D.dirs j ∧ D.dirs i = insert F (D.dirs j) ∧
      (D.dirs i).card = 4 ∧ (D.dirs j).card = 3 ∧
      ∀ G ∈ D.dirs j, D.tipo (.sitio j G) = .identidad ∧
        D.par (.sitio j G) = .sitio i G := by
  obtain ⟨hp,hi',hne,_⟩ := v_par hv (hayMarca hm)
  cases h : D.par .marca with
  | marca => contradiction
  | nudo k t =>
    rw [h] at hp
    have := ((nudo_mem D k t).mp hp).1
    omega
  | sitio i F =>
    rw [h] at hp hi'
    obtain ⟨hi,hF⟩ := (sitio_mem D i F).mp hp
    let j := 1 - i
    have hj : j < D.q := by unfold j; omega
    have hij : i ≠ j := by unfold j; omega
    have extra (G : Fam) : D.par .marca ≠ .sitio j G := by simp [h,hij]
    have comun (G : Fam) (hG : G ∈ D.dirs j) :=
      alOtro hv hm hq hk hj hi hij.symm hG (extra G) (fun _ _ => by omega)
    have hno : F ∉ D.dirs j := by
      intro hjF
      have he := (v_par hv ((sitio_mem D j F).mpr ⟨hj,hjF⟩)).2.1
      rw [(comun F hjF).2,hi'] at he
      contradiction
    have hd : D.dirs i = insert F (D.dirs j) := by
      ext G
      rw [mem_insert]
      constructor
      · intro hG
        by_cases e : G = F
        · exact Or.inl e
        · exact Or.inr (alOtro hv hm hq hk hi hj hij hG
            (by simp [h,Ne.symm e]) (fun _ _ => by omega)).1
      · rintro (rfl | hG)
        · exact hF
        · exact (comun G hG).1
    have hcard := congrArg Finset.card hd
    rw [card_insert_of_not_mem hno] at hcard
    have hci := v_card hv hi
    have hcj := v_card hv hj
    refine ⟨i,hi,j,hj,hij,F,rfl,hno,hd,by omega,by omega,?_⟩
    intro G hG
    exact ⟨(resto hv hm hk ((sitio_mem D j G).mpr ⟨hj,hG⟩) (extra G)).1,
      (comun G hG).2⟩

/-- Dos sitios y un nudo. El nudo es cúbico y toca a la marca y
a ambos sitios. Todas las otras direcciones se emparejan directamente. -/
theorem conNudo (hv : D.Valido) (hm : D.marca ≠ none) (hq : D.q = 2)
    (hk : D.k + D.xb = 1) (hn : D.m = 1) :
    D.puertos 0 = 3 ∧ (∃ t, D.par .marca = .nudo 0 t) ∧ D.dirs 0 = D.dirs 1 ∧
    (∀ i < D.q, D.fam 0 ∈ D.dirs i ∧
      D.tipo (.sitio i (D.fam 0)) = .identidad ∧
      ∃ t, D.par (.sitio i (D.fam 0)) = .nudo 0 t) ∧
    ∀ F ∈ D.dirs 0, F ≠ D.fam 0 → D.tipo (.sitio 0 F) = .identidad ∧
      D.par (.sitio 0 F) = .sitio 1 F := by
  let W := (range (D.puertos 0)).image (Puerto.nudo 0)
  let U := (range D.q).image (fun i => D.par (.sitio i (D.fam 0)))
  have hw : W.card = D.puertos 0 := by
    unfold W
    rw [card_image_of_injective _ (fun _ _ h => (Puerto.nudo.inj h).2),card_range]
  have hu : U.card ≤ D.q := card_image_le.trans (card_range _).le
  have h3 := v_puertos hv (κ:=0) (by omega)
  have hs : W ⊆ insert (D.par .marca) U := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    by_cases he : Puerto.nudo 0 t = D.par .marca
    · exact mem_insert.mpr (Or.inl he)
    have hmem := (nudo_mem D 0 t).mpr ⟨by omega,mem_range.mp ht⟩
    obtain ⟨hid,hno⟩ := reservada hv hmem (by rw [parMarcado hv hm hk]; simp [he])
    obtain ⟨hf,hnd⟩ := v_ident hv hmem hid
    obtain ⟨hp',hi,_,_⟩ := v_par hv hmem
    cases ha : D.par (.nudo 0 t) with
    | marca => contradiction
    | nudo k u => simp [ha,Puerto.esNudo] at hnd
    | sitio i F =>
      rw [ha] at hf hp' hi
      have he' : F = D.fam 0 := hf
      rw [he'] at hi
      exact mem_insert_of_mem (mem_image.mpr
        ⟨i,mem_range.mpr ((sitio_mem D i F).mp hp').1,hi⟩)
  have hc := card_insert_le (D.par .marca) U
  have heq := eq_of_subset_of_card_le hs (by omega)
  have heq' := congrArg Finset.card heq
  have hm' : D.par .marca ∈ W := by rw [heq]; exact mem_insert_self _ _
  obtain ⟨t,_,ht⟩ := mem_image.mp hm'
  have extra (i : ℕ) (F : Fam) : D.par .marca ≠ .sitio i F := by rw [← ht]; simp
  have nudo (i) (hi : i < D.q) :
      D.fam 0 ∈ D.dirs i ∧ D.tipo (.sitio i (D.fam 0)) = .identidad ∧
        ∃ t, D.par (.sitio i (D.fam 0)) = .nudo 0 t := by
    have hp : D.par (.sitio i (D.fam 0)) ∈ W := by
      rw [heq]
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    obtain ⟨u,_,hu'⟩ := mem_image.mp hp
    have hmem : Puerto.sitio i (D.fam 0) ∈ D.Puertos := by
      by_contra hno
      rw [(v_fuera hv hno).1] at hu'
      contradiction
    exact ⟨((sitio_mem D _ _).mp hmem).2,(resto hv hm hk hmem (extra i _)).1,u,hu'.symm⟩
  have par {i j} (hi : i < D.q) (hj : j < D.q) (hne : i ≠ j)
      {F} (hF : F ∈ D.dirs i) (hf : F ≠ D.fam 0) :=
    alOtro hv hm hq hk hi hj hne hF (extra i F) (fun k hk' => by
      rw [show k = 0 by omega]; exact hf.symm)
  have h0 : 0 < D.q := by omega
  have h1 : 1 < D.q := by omega
  refine ⟨by omega,⟨t,ht.symm⟩,?_,nudo,?_⟩
  · ext F
    by_cases hf : F = D.fam 0
    · rw [hf]
      exact iff_of_true (nudo 0 h0).1 (nudo 1 h1).1
    · exact ⟨fun hF => (par h0 h1 (by decide) hF hf).1,
        fun hF => (par h1 h0 (by decide) hF hf).1⟩
  · intro F hF hf
    exact ⟨(resto hv hm hk ((sitio_mem D 0 F).mpr ⟨h0,hF⟩) (extra 0 F)).1,
      (par h0 h1 (by decide) hF hf).2⟩

variable {T : Tablero} {X : Campos T}

/-- Filtro que puede aplicarse antes de sumar los índices de las redes. -/
def admitido (D : Diagrama) := perfil D ∧ D.k + D.xb + D.q ≤ 3

theorem filtra (E : Etiquetas X) (j : ℕ) :
    reducida E (sumasFinitas j T).2.choose =
      reducida E ((sumasFinitas j T).2.choose.filter admitido) := by
  unfold reducida
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro D hd hn
  obtain ⟨hv,hc,hm,_⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp hd
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  have hg : gradoAuxiliar (fichasRed E D i) = 1 := congrArg Prod.snd (mem_filter.mp hi).2
  obtain ⟨_,_,hk,hp⟩ := clasifica _ hv hc hm hg ha.1
  exact (hn (mem_filter.mpr ⟨hd,hp,hk⟩)).elim

/-- Catálogo de formas comprimidas marcadas al coste uno. Se conservan
las dos orientaciones de los sitios y todas las etiquetas de puerto. -/
def lista (D : Diagrama) : Prop :=
  (D.q = 0 ∧ D.m = 1 ∧ D.puertos 0 = 3) ∨
  (D.q = 1 ∧ D.m = 0 ∧ (D.dirs 0).card = 3 ∧
    ∃ F ∈ D.dirs 0, ∃ G ∈ D.dirs 0, F ≠ G ∧ Puerto.sitio 0 F ∈ enlaces D ∧
      D.par (.sitio 0 F) = .sitio 0 G) ∨
  (D.q = 2 ∧ D.k + D.xb = 1 ∧
    ((D.m = 0 ∧ ∃ i < D.q, ∃ j < D.q, i ≠ j ∧ ∃ F, D.par .marca = .sitio i F ∧
      F ∉ D.dirs j ∧ D.dirs i = insert F (D.dirs j) ∧
      (D.dirs i).card = 4 ∧ (D.dirs j).card = 3 ∧
      ∀ G ∈ D.dirs j, D.tipo (.sitio j G) = .identidad ∧
        D.par (.sitio j G) = .sitio i G) ∨
    (D.m = 1 ∧ D.puertos 0 = 3 ∧ (∃ t, D.par .marca = .nudo 0 t) ∧ D.dirs 0 = D.dirs 1 ∧
      (∀ i < D.q, D.fam 0 ∈ D.dirs i ∧ D.tipo (.sitio i (D.fam 0)) = .identidad ∧
        ∃ t, D.par (.sitio i (D.fam 0)) = .nudo 0 t) ∧
      ∀ F ∈ D.dirs 0, F ≠ D.fam 0 → D.tipo (.sitio 0 F) = .identidad ∧
        D.par (.sitio 0 F) = .sitio 1 F)))

theorem forma (A : Ficha D) (hv : D.Valido) (hc : D.Conexo) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) (ha : reales A = 2) (hj : D.coste = 1) : lista D := by
  obtain ⟨_,_,_,hp⟩ := clasifica A hv hc hm hg ha
  have k2 (hq : D.q = 2) : D.k + D.xb = 1 := by
    have h := (ordinarios A hv hc hm hg ha (by omega)).2.2.1
    omega
  unfold lista
  rcases hp with ⟨hq,hn⟩ | ⟨hq,hn⟩ | ⟨hq,hn⟩ | ⟨hq,hn⟩
  · exact Or.inl ⟨hq,hn,cubico hv hm hq hn hj⟩
  · obtain ⟨_,hd,F,hF,G,hG,he,hen,he',_,_⟩ := lazo A hv hc hm hg ha hq
    exact Or.inr (Or.inl ⟨hq,hn,hd,F,hF,G,hG,he,hen,he'⟩)
  · have hk := k2 hq
    exact Or.inr (Or.inr ⟨hq,hk,Or.inl ⟨hn,sinNudo hv hm hq hk hn⟩⟩)
  · have hk := k2 hq
    exact Or.inr (Or.inr ⟨hq,hk,Or.inr ⟨hn,conNudo hv hm hq hk hn⟩⟩)

theorem filtraUno (E : Etiquetas X) :
    reducida E (sumasFinitas 1 T).2.choose =
      reducida E ((sumasFinitas 1 T).2.choose.filter lista) := by
  unfold reducida
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro D hd hn
  obtain ⟨hv,hc,hm,hj⟩ := ((sumasFinitas 1 T).2.choose_spec.1 D).mp hd
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  have hg : gradoAuxiliar (fichasRed E D i) = 1 := congrArg Prod.snd (mem_filter.mp hi).2
  exact (hn (mem_filter.mpr ⟨hd,forma _ hv hc hm hg ha.1 (by simpa using hj)⟩)).elim

end
end ReinasNexos.Nudos
