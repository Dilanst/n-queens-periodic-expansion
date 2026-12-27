import ReinasRetorno

/-! En el grado (2,1), con dos sitios ordinarios, todos los campos son
elementales. El rango de las identidades fija la casilla común. -/
namespace ReinasFisica.Ordinarios
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina ReinasRamas
open ReinasTerna.Puerto (sitioLeido sitioRama sitioFisico coincide entrada orienta pesos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 2600
variable {D : Diagrama} {T : Tablero} {X : Campos T}

def vacias (A : Ficha D) :=
  ∀ p ∈ enlaces D, Abiertas.pasa p p (A.cadena p)

def localiza (A : Ficha D) := (∀ i, A.orden i = 0) ∧ vacias A

def libre (D : Diagrama) (k : ℕ) :=
  ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧
      D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo k t

theorem elementalCampo (A : Ficha D) (hv : D.Valido) (ha : vacias A)
    {p : Puerto} (hp : p ∈ D.Puertos) (ht : D.tipo p = .campo) : enCampo A p := by
  have hq (u : Puerto) (hu : u ∈ enlaces D) : longitud (A.cadena u) = 0 := by
    simpa only [Abiertas.pasa,if_pos rfl] using ha u hu
  refine ⟨ht,?_⟩
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  split
  next h => simp [tramos,hq p (mem_filter.mpr ⟨hp,ht,h⟩)]
  next h =>
    have ho : (D.par p).orden < (D.par (D.par p)).orden := by
      rw [hpp]
      have := show p.orden ≠ (D.par p).orden from fun e => hne (orden_inj e).symm
      omega
    simp [tramos,hq (D.par p) (mem_filter.mpr ⟨hp',htt.trans ht,ho⟩)]

theorem esCampo (hv : D.Valido) (hm : D.marca = none)
    {k t : ℕ} (hk : libre D k) (hp : Puerto.nudo k t ∈ D.Puertos) :
    D.tipo (.nudo k t) = .campo := by
  cases h : D.tipo (.nudo k t) with
  | campo => rfl
  | identidad =>
    obtain ⟨ha,hb,_,hc⟩ := v_par hv hp
    have hn := (v_ident hv hp h).2
    cases he : D.par (.nudo k t) with
    | marca => simp [he,marca_mem,hm] at ha
    | nudo => simp [he,Puerto.esNudo] at hn
    | sitio i F =>
      rw [he] at ha hb hc
      obtain ⟨hi,hF⟩ := (sitio_mem _ _ _).mp ha
      exact (hk ⟨i,F,t,hi,hF,hc.trans h,hb⟩).elim

theorem cuentaLibres (A : Ficha D) (hv : D.Valido) (hm : D.marca = none)
    (ha : vacias A) : (libres A).card = D.f := by
  apply le_antisymm (Vacio.libresLe A hv)
  refine card_le_card ?_
  intro k hk
  obtain ⟨hk,h⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk,?_⟩
  intro t ht
  have hp := (nudo_mem D k t).mpr ⟨mem_range.mp hk,ht⟩
  exact Or.inl (elementalCampo A hv ha hp (esCampo hv hm h hp))

structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  conexo : D.Conexo
  marca : D.marca = none
  coste : D.coste = 1
  sitios : D.q = 2

theorem campos (hf : Forma D) (hr : D.rango = 2) : D.k = D.f + 1 := by
  have hj := hf.coste
  rw [Diagrama.coste,hr,hf.sitios,show D.xb = 0 by simp [Diagrama.xb,hf.marca]] at hj
  omega

theorem necesaria (A : Ficha D) (hf : Forma D) (ha : sinExceso A) (hs : Catalogo.soporte A) :
    D.rango = 2 ∧ localiza A := by
  have hq := hf.sitios
  have hl := ha.1
  unfold reales at hl
  obtain ⟨_,_,_,_,hr⟩ := hs.resolve_left (fun h => by have := h.1; omega)
  refine ⟨(hr hq).1,fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    ha.2.1 i (mem_univ _),?_⟩
  intro p hp
  have hz : longitudTotal A = 0 := by omega
  simp only [Abiertas.pasa,if_pos rfl]
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz p hp

theorem suficiente (A : Ficha D) (hf : Forma D) (hr : D.rango = 2) (hl : localiza A) :
    (gradoSitios A,gradoAuxiliar A) = (2,1) ∧
    ¬(D.q = 0 ∧ Cadenas.Paralelas A) ∧ sinExceso A ∧ Catalogo.soporte A := by
  have hq := hf.sitios
  have h (p) (hp : p ∈ enlaces D) : longitud (A.cadena p) = 0 := by
    simpa only [Abiertas.pasa,if_pos rfl] using hl.2 p hp
  have ht : longitudTotal A = 0 := sum_eq_zero h
  have hs : (∑ p ∈ enlaces D, (A.cadena p).sitios.sum) = 0 :=
    sum_eq_zero fun p hp => by rw [List.length_eq_zero_iff.mp (h p hp),List.sum_nil]
  have ho : (∑ i, A.orden i) = 0 := sum_eq_zero fun i _ => hl.1 i
  have he : sinExceso A := ⟨by simp [reales,ht,hq],ho,hs⟩
  have ha : gradoSitios A = 2 := by
    unfold gradoSitios
    simp only [sum_add_distrib,ho,hs,sum_eq_zero h,sum_const,smul_eq_mul,card_univ,
      Fintype.card_fin,hq,mul_one,zero_add,add_zero]
  have hm : marcaIdentidad A = ∅ := by simp [marcaIdentidad,marca_mem,hf.marca]
  have hp : paresElementales A = D.k := by
    unfold paresElementales
    rw [sum_congr rfl (show ∀ p ∈ enlaces D, (tramos (A.cadena p)).card = 1 from
      fun p hp => by simp [tramos,h p hp]),sum_const,smul_eq_mul,mul_one]
    rfl
  have hg : gradoAuxiliar A = 1 := by
    rw [gradoAuxiliar,hm,card_empty,hp,cuentaLibres A hf.valida hf.marca hl.2,campos hf hr]
    omega
  exact ⟨Prod.ext ha hg,fun hc => by have := hc.1; omega,he,
    .inr ⟨by omega,(Nudos.pagosOrdinarios A hf.valida hf.conexo hg he.1 (by omega)).2⟩⟩

def lectura (E : Etiquetas X) (D : Diagrama) :=
  ∑ i ∈ (redAbierta X D).claves with localiza (fichasRed E D i), (redAbierta X D).peso i

theorem recorta (E : Etiquetas X) (hf : Forma D) :
    Resta.resto E D = if D.rango = 2 then lectura E D else 0 := by
  split
  next hr =>
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter]
    exact ⟨fun ⟨hi,_,_,ha,hs⟩ => ⟨hi,(necesaria _ hf ha hs).2⟩,
      fun ⟨hi,hl⟩ => ⟨hi,suficiente _ hf hr hl⟩⟩
  next hr =>
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨_,_,_,ha,hs⟩ := mem_filter.mp hi
    exact (hr (necesaria _ hf ha hs).1).elim

def parLeido (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    D.tipo p = .campo → Abiertas.pasa p p (leePuerto E D pos lam mu p a),
    (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      vacias (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ D.primeros, parLeido E D pos lam mu p := by
  rw [← prod_attach D.primeros (parLeido E D pos lam mu),← univ_eq_attach]
  unfold parLeido
  rw [prod_univ_sum (fun p : D.primeros => (parAbierto X D pos lam mu p).claves.filter
    (fun a => D.tipo p = .campo → Abiertas.pasa p p (leePuerto E D pos lam mu p a)))
    (fun p a => (parAbierto X D pos lam mu p).peso a)]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [prodPaq,mem_filter,Fintype.mem_piFinset]
  have hh (p) (hp : p ∈ D.primeros) :
      (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
        leePuerto E D pos lam mu p (a ⟨p,hp⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp]
  constructor
  · rintro ⟨hm,h⟩ p
    refine ⟨hm p,?_⟩
    intro ht
    rw [← hh p p.property]
    obtain ⟨hp,ho⟩ := mem_filter.mp p.property
    exact h p (mem_filter.mpr ⟨hp,ht,ho⟩)
  · intro h
    refine ⟨fun p => (h p).1,?_⟩
    intro p hp
    obtain ⟨hp,ht,ho⟩ := mem_filter.mp hp
    have hmem : p ∈ D.primeros := mem_filter.mpr ⟨hp,ho⟩
    rw [hh p hmem]
    exact (h ⟨p,hmem⟩).2 ht

def termino (E : Etiquetas X) (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n) :=
  ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
    ∑ mu ∈ D.lineasMarca T, Paralelas.factor T D *
      ((∏ i : Fin D.q, sitioLeido E (D.dirs i) (pos i).1 (pos i).2) *
       ∏ p ∈ D.primeros, parLeido E D pos lam mu p)

theorem desarma (E : Etiquetas X) (D : Diagrama) :
    lectura E D = ∑ pos, termino E D pos := by
  unfold lectura termino
  rw [sum_filter]
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => sum_congr rfl fun mu _ => ?_
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  let B := fun p : D.primeros => parAbierto X D pos lam mu p
  let J := fun b : (prodPaq A).indice => ∀ i : Fin D.q,
    E.sitio (D.dirs i) (pos i).1 (pos i).2 (b i) = 0
  have he : (∑ b ∈ (prodPaq A).claves with J b, (prodPaq A).peso b) =
      ∏ i : Fin D.q, sitioLeido E (D.dirs i) (pos i).1 (pos i).2 := by
    unfold sitioLeido
    rw [prod_univ_sum (fun i : Fin D.q => (A i).claves.filter
      (fun b => E.sitio (D.dirs i) (pos i).1 (pos i).2 b = 0)) (fun i b => (A i).peso b)]
    refine sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [prodPaq,mem_filter,Fintype.mem_piFinset,J]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [← he,sum_filter,sum_mul,mul_sum]
  simp only [terminoAbierto,escalaPaq,cruzaPaq,sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [← extrae E D pos lam mu b,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hiff : localiza (fichasRed E D ⟨pos,lam,mu,b,a⟩) ↔ J b ∧
       vacias (fichasRed E D ⟨pos,lam,mu,b,a⟩) := Iff.rfl
  rw [hiff]
  by_cases hb : J b <;>
    by_cases hp : vacias (fichasRed E D ⟨pos,lam,mu,b,a⟩) <;>
    simp only [hb,hp,true_and,false_and,if_true,if_false,mul_zero,zero_mul,
      Paralelas.factor,mul_assoc,A,B]

theorem evalua (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
    parLeido E D pos lam mu p =
      entrada T D pos lam mu p (Abiertas.campoLeido E p p) :=
  pesos E p p (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
    (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo

theorem anula (E : Etiquetas X) (hv : D.Valido)
    (pos : Fin D.q → Fin T.n × Fin T.n) (hs : ¬ct_S D pos) :
    termino E D pos = 0 := by
  refine sum_eq_zero fun lam _ => sum_eq_zero fun mu _ => ?_
  let T' := tableroZ T T.x (fun _ _ => 1)
  obtain ⟨p,hp,he⟩ := prod_eq_zero_iff.mp (ct_cero_S hv T' pos lam mu hs)
  have ht : D.tipo p = .identidad := by
    cases h : D.tipo p with
    | identidad => rfl
    | campo =>
      unfold Diagrama.entrada at he
      rw [h] at he
      cases ha : p.esNudo <;> cases hb : (D.par p).esNudo <;> simp [ha,hb,T',tableroZ] at he
  have he' : D.entrada T pos lam mu p = 0 := by
    unfold Diagrama.entrada at he ⊢
    rw [ht] at he ⊢
    cases ha : p.esNudo <;> cases hb : (D.par p).esNudo <;> rw [ha,hb] at he <;> exact he
  have hz : parLeido E D pos lam mu p = 0 := by
    simp [evalua,entrada,he',ht,ReinasTerna.Puerto.orienta]
  rw [prod_eq_zero hp hz,mul_zero,mul_zero]

theorem casilla (E : Etiquetas X) (hv : D.Valido) (hq : 0 < D.q) (hd : ∀ i j, D.Mismo i j) :
    lectura E D = ∑ u : Fin T.n × Fin T.n, termino E D (fun _ => u) := by
  let f := fun u : Fin T.n × Fin T.n => fun _ : Fin D.q => u
  let i : Fin D.q := ⟨0,hq⟩
  have hin : Function.Injective f := fun _ _ h => congrFun h i
  have him : (∑ p ∈ univ.image f, termino E D p) = ∑ u, termino E D (f u) :=
    sum_image hin.injOn
  rw [desarma]
  refine Eq.trans ?_ him
  symm
  refine sum_subset (subset_univ _) fun pos _ hn => anula E hv pos ?_
  intro hs
  exact hn (mem_image.mpr ⟨pos i,mem_univ _,funext fun j => coincide hs (hd i j)⟩)

variable {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def nucleo (_Y : DatosRama n s J p b B K r U L R C w) (i j : Linea) : ℂ :=
  dTorres (soporte n R) (soporte n C) s i j

theorem campoRama (Y : DatosRama n s J p b B K r U L R C w) (a : Puerto) :
    Abiertas.campoLeido (Balance.motor Y).etiquetas a a = nucleo Y := by
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  funext x y
  refine (Abiertas.localiza S A E s (2*r) N I W a a x y).trans ?_
  rw [if_pos rfl]
  exact Paralelas.baseEq _ _ _ _ _ _ _ _ _ _

def paquete (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) (lam : Fin D.m → ℤ) :=
  let T := (Balance.motor Y).T
  ∏ a ∈ D.primeros, entrada T D (fun _ => u) lam 0 a (nucleo Y)

def etiquetas (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) :=
  ∑ lam ∈ ReinasRetorno.Marca.lineas (Balance.motor Y).T D, paquete Y D u lam

theorem porDiagrama (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) (hf : Forma D) (hr : D.rango = 2) :
    lectura (Balance.motor Y).etiquetas D =
      ((2*r:ℝ):ℂ)^2 * ∑ u, ReinasRetorno.Marca.sitio Y u ^ 2 *
        (Paralelas.factor (Balance.motor Y).T D * etiquetas Y D u) := by
  let M := Balance.motor Y
  have hq := hf.sitios
  have hd := (Nudos.rangoDos hq).2 hr
  rw [casilla _ hf.valida (by omega) hd,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hm : D.lineasMarca M.T = {0} := by simp [Diagrama.lineasMarca,hf.marca]
  have hs (i : Fin D.q) :
      sitioLeido M.etiquetas (D.dirs i) u.1 u.2 = ((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y u := by
    rw [sitioRama Y hN]
    simp [sitioFisico,ReinasRetorno.Marca.sitio,mul_ite]
  dsimp only [termino,etiquetas,ReinasRetorno.Marca.lineas]
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [hm,sum_singleton,prod_congr rfl (fun i _ => hs i),prod_const,card_univ,Fintype.card_fin]
  rw [show (((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y u)^D.q =
      (((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y u)^2 by rw [hq]]
  simp only [evalua,campoRama,paquete]
  ring

def lista (T : Tablero) :=
  (sumasFinitas 1 T).1.choose.filter fun D => D.q = 2 ∧ D.rango = 2

theorem forma (h : D ∈ (sumasFinitas 1 T).1.choose) (hq : D.q = 2) : Forma D := by
  obtain ⟨hv,hc,hm,hj⟩ := ((sumasFinitas 1 T).1.choose_spec.1 D).mp h
  exact ⟨hv,hc,hm,by simpa using hj,hq⟩

theorem catalogada (h : D ∈ lista T) : Forma D ∧ D.rango = 2 := by
  obtain ⟨h,hq,hr⟩ := mem_filter.mp h
  exact ⟨forma h hq,hr⟩

theorem seleccion (E : Etiquetas X) :
    ReinasTerna.Vuelta.ordinarios E 2 = ∑ D ∈ lista T, lectura E D := by
  unfold ReinasTerna.Vuelta.ordinarios lista
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun D hd => ?_
  by_cases h : D.q = 2
  · rw [if_pos h,recorta E (forma hd h)]
    simp only [h,true_and]
  simp [h]

theorem fisicaBruta (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) :
    ReinasTerna.Vuelta.ordinarios (Balance.motor Y).etiquetas 2 =
      ((2*r:ℝ):ℂ)^2 * ∑ D ∈ lista (Balance.motor Y).T, ∑ u,
        ReinasRetorno.Marca.sitio Y u ^ 2 * (Paralelas.factor (Balance.motor Y).T D * etiquetas Y D u) := by
  rw [seleccion,mul_sum]
  exact sum_congr rfl fun _ h => porDiagrama Y hN (catalogada h).1 (catalogada h).2

/-- Los tres primeros puertos de cada nudo tienen que ser extremos
de campo o consumir un puerto ordinario de su propia familia. Sólo
los nudos no libres admiten la segunda posibilidad. -/
theorem limite (hf : Forma D) (hr : D.rango = 2) : D.m ≤ 2 := by
  let F := (range D.m).filter (libre D)
  let P := range D.m \ F
  let C := (range D.q ×ˢ P).image fun b => Puerto.sitio b.1 (D.fam b.2)
  let V := (range D.m ×ˢ range 3).image fun b => Puerto.nudo b.1 b.2
  let K := D.Puertos.filter fun p => D.tipo p = .campo
  have hF : F.card = D.f := by
    unfold Diagrama.f
    exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)
  have hP : P.card = D.m - D.f := by
    dsimp only [P]
    rw [Finset.card_sdiff (show F ⊆ range D.m from filter_subset _ _),card_range,hF]
  have hC : C.card ≤ 2 * (D.m-D.f) := by
    refine card_image_le.trans ?_
    rw [card_product,card_range,hf.sitios,hP]
  have hV : V.card = D.m * 3 := by
    have hi : Function.Injective (fun b : ℕ × ℕ => Puerto.nudo b.1 b.2) :=
      fun _ _ e => Prod.ext (Puerto.nudo.inj e).1 (Puerto.nudo.inj e).2
    dsimp only [V]
    rw [card_image_of_injective _ hi,card_product,card_range,card_range]
  have hsub : V ⊆ K ∪ C.image D.par := by
    intro p hp
    obtain ⟨⟨k,t⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hk,ht⟩ := mem_product.mp h
    have hk' := mem_range.mp hk
    have hp' := (nudo_mem D k t).mpr ⟨hk',lt_of_lt_of_le (mem_range.mp ht) (v_puertos hf.valida hk')⟩
    cases h : D.tipo (.nudo k t) with
    | campo => exact mem_union_left _ (mem_filter.mpr ⟨hp',h⟩)
    | identidad =>
      have hkP : k ∈ P := by
        refine mem_sdiff.mpr ⟨hk,?_⟩
        intro he
        have hx := esCampo hf.valida hf.marca (mem_filter.mp he).2 hp'
        rw [h] at hx
        contradiction
      obtain ⟨ha,hb,_,_⟩ := v_par hf.valida hp'
      obtain ⟨he,hn⟩ := v_ident hf.valida hp' h
      refine mem_union_right _ (mem_image.mpr ⟨_,?_,hb⟩)
      cases h' : D.par (.nudo k t) with
      | marca => simp [h',marca_mem,hf.marca] at ha
      | nudo => simp [h',Puerto.esNudo] at hn
      | sitio i G =>
        rw [h'] at he ha
        have hg : G = D.fam k := he
        exact mem_image.mpr ⟨(i,k),mem_product.mpr ⟨mem_range.mpr
          ((sitio_mem _ _ _).mp ha).1,hkP⟩,by simp [hg]⟩
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have hK : K.card ≤ 2*D.k := fn_campo hf.valida
  have he : (C.image D.par).card ≤ C.card := card_image_le
  have hle : D.f ≤ D.m := by
    rw [← hF]
    exact (card_filter_le _ _).trans (card_range _).le
  have := campos hf hr
  omega

def valores (T : Tablero) (D : Diagrama) (u : Fin T.n × Fin T.n) (k : Fin D.m) :=
  (T.lineas (D.fam k)).filter fun z => libre D k ∨ z = idx (D.fam k) u.1 u.2

def asignaciones (T : Tablero) (D : Diagrama) (u : Fin T.n × Fin T.n) :=
  Fintype.piFinset (valores T D u)

/-- Se mantiene libre cada nudo que sólo toca campos. El resto de
las etiquetas se pueden fijar antes de efectuar los productos. -/
theorem fija (Y : DatosRama n s J p b B K r U L R C w) (hv : D.Valido)
    (u : Fin n × Fin n) (lam : Fin D.m → ℤ)
    (hl : lam ∈ ReinasRetorno.Marca.lineas (Balance.motor Y).T D)
    (hn : lam ∉ asignaciones (Balance.motor Y).T D u) :
    paquete Y D u lam = 0 := by
  let T := (Balance.motor Y).T
  have hx : ∃ k : Fin D.m, ¬libre D k ∧ lam k ≠ idx (D.fam k) u.1 u.2 := by
    by_contra! ha
    apply hn
    refine Fintype.mem_piFinset.mpr fun k => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hl k,?_⟩
    by_cases h : libre D k
    · exact Or.inl h
    · exact Or.inr (ha k h)
  obtain ⟨k,hk,he⟩ := hx
  unfold libre at hk
  obtain ⟨i,F,t,hi,hF,ht,hp⟩ := not_not.mp hk
  have h := (sitio_mem D i F).mpr ⟨hi,hF⟩
  obtain ⟨ha,hinv,hne,hc⟩ := v_par hv h
  have hne' : D.lineaP T (fun _ => u) lam 0 (.sitio i F) ≠
      D.lineaP T (fun _ => u) lam 0 (D.par (.sitio i F)) := by
    rw [hp,Diagrama.lineaP,dif_pos hi,Diagrama.lineaP,dif_pos k.isLt]
    intro h'
    apply he
    rw [← show F = D.fam k from congrArg Prod.fst h']
    exact (congrArg Prod.snd h').symm
  by_cases ho : (Puerto.sitio i F).orden < (D.par (.sitio i F)).orden
  · exact prod_eq_zero (mem_filter.mpr ⟨h,ho⟩)
      (ReinasRetorno.Marca.ceroIdentidad _ _ _ _ _ ht hne')
  have ho' : (D.par (.sitio i F)).orden < (D.par (D.par (.sitio i F))).orden := by
    rw [hinv]
    have hh : (Puerto.sitio i F).orden ≠ (D.par (.sitio i F)).orden :=
      fun e => hne (orden_inj e).symm
    omega
  exact prod_eq_zero (mem_filter.mpr ⟨ha,ho'⟩)
    (ReinasRetorno.Marca.ceroIdentidad _ _ _ _ _ (hc.trans ht) (by rw [hinv]; exact hne'.symm))

theorem recorte (Y : DatosRama n s J p b B K r U L R C w) (hv : D.Valido)
    (u : Fin n × Fin n) :
    etiquetas Y D u =
      ∑ lam ∈ asignaciones (Balance.motor Y).T D u, paquete Y D u lam := by
  symm
  refine sum_subset ?_ (fun lam hl hn => fija Y hv u lam hl hn)
  intro lam hl
  exact Fintype.mem_piFinset.mpr fun k => (mem_filter.mp (Fintype.mem_piFinset.mp hl k)).1

/-- El color de una línea sólo registra la pertenencia a uno de los
dos ejes o al complemento. La clasificación usa exactamente R y C. -/
abbrev Eje := Option Bool

def color (_Y : DatosRama n s J p b B K r U L R C w) (i : Linea) : Eje :=
  if i ∈ soporte n R then some true else if i ∈ soporte n C then some false else none

def par (a b : Eje) : ℂ :=
  match a,b with
  | some i,some j => if i = j then 3/4 else -(1/4)
  | _,_ => 0

theorem escala (Y : DatosRama n s J p b B K r U L R C w) (i j : Linea) :
    (s:ℂ) * nucleo Y i j = par (color Y i) (color Y j) := by
  have hd := separadas n Y.H.separa
  have hi : i ∈ soporte n R → i ∉ soporte n C := fun h => disjoint_left.mp hd h
  have hj : j ∈ soporte n R → j ∉ soporte n C := fun h => disjoint_left.mp hd h
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  unfold nucleo dTorres filaT color
  split_ifs <;> first | exact (hi (by assumption) (by assumption)).elim | exact (hj (by assumption) (by assumption)).elim | (simp [par] <;> field_simp <;> ring)

def sitio (u : Fin n × Fin n) (F : Fam) : Linea := (F,idx F u.1 u.2)

def tipos (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (lam : Fin D.m → ℤ) (k : Fin D.m) :=
  color Y (D.fam k,lam k)

def extremo (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) (μ : Fin D.m → Eje) : Puerto → Eje
  | .marca => none
  | .sitio _ F => color Y (sitio u F)
  | .nudo k _ => if h : k < D.m then μ ⟨k,h⟩ else none

theorem leeExtremo (Y : DatosRama n s J p b B K r U L R C w)
    (hf : Forma D) (u : Fin n × Fin n) (lam : Fin D.m → ℤ)
    {a : Puerto} (ha : a ∈ D.Puertos) :
    color Y (D.lineaP (Balance.motor Y).T (fun _ => u) lam 0 a) =
      extremo Y D u (tipos Y D lam) a := by
  cases a with
  | marca => simp [marca_mem,hf.marca] at ha
  | sitio i F =>
    rw [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    rfl
  | nudo k t =>
    have h := ((nudo_mem _ _ _).mp ha).1
    rw [Diagrama.lineaP,dif_pos h,extremo,dif_pos h]
    rfl

theorem fijaExtremo (hf : Forma D) (u : Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (hl : lam ∈ asignaciones T D u)
    {a : Puerto} (ha : a ∈ D.Puertos) (ht : D.tipo a = .identidad) :
    D.lineaP T (fun _ => u) lam 0 a = sitio u (D.famP a) := by
  cases a with
  | marca => simp [marca_mem,hf.marca] at ha
  | sitio i F =>
    rw [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    rfl
  | nudo k t =>
    have hk := ((nudo_mem _ _ _).mp ha).1
    have h : ¬libre D k := fun h => by
      have e := esCampo hf.valida hf.marca h ha
      rw [ht] at e
      contradiction
    have he : lam ⟨k,hk⟩ = idx (D.fam k) u.1 u.2 :=
      (mem_filter.mp (Fintype.mem_piFinset.mp hl ⟨k,hk⟩)).2.resolve_left h
    rw [Diagrama.lineaP,dif_pos hk,he]
    rfl

def signo (D : Diagrama) (a : Puerto) : ℂ :=
  match D.tipo a,a.esNudo,(D.par a).esNudo with
  | .identidad,false,false => -1
  | .identidad,true,true => 0
  | .identidad,_,_ => 1
  | .campo,false,true => -1
  | .campo,true,false => -1
  | .campo,_,_ => 1

def pesoPar (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) (μ : Fin D.m → Eje) (a : Puerto) : ℂ :=
  let t := extremo Y D u μ
  signo D a * (if D.tipo a = .campo then par (t a) (t (D.par a)) else 1)

theorem simetria (a b : Eje) : par a b = par b a := by
  cases a <;> cases b <;> simp [par,eq_comm]

set_option maxHeartbeats 320000 in
theorem porPar (Y : DatosRama n s J p b B K r U L R C w)
    (hf : Forma D) (u : Fin n × Fin n) (lam : Fin D.m → ℤ)
    (hl : lam ∈ asignaciones (Balance.motor Y).T D u) {a : Puerto} (ha : a ∈ D.primeros) :
    (if D.tipo a = .campo then (s:ℂ) else 1) *
      entrada (Balance.motor Y).T D (fun _ => u) lam 0 a (nucleo Y) =
      pesoPar Y D u (tipos Y D lam) a := by
  have hp := (mem_filter.mp ha).1
  obtain ⟨hb,_,_,hh⟩ := v_par hf.valida hp
  let x := D.lineaP (Balance.motor Y).T (fun _ => u) lam 0
  cases ht : D.tipo a with
  | identidad =>
    have he : x a = x (D.par a) := by
      dsimp only [x]
      rw [fijaExtremo (T := (Balance.motor Y).T) (D := D) hf u lam hl hp ht,fijaExtremo (T := (Balance.motor Y).T) (D := D) hf u lam hl hb (hh.trans ht),
        (v_ident hf.valida hp ht).1]
    cases h₁ : a.esNudo <;> cases h₂ : (D.par a).esNudo <;>
      simp [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,ht,h₁,h₂,pesoPar,signo,delta,show
        D.lineaP (Balance.motor Y).T (fun _ => u) lam 0 a =
        D.lineaP (Balance.motor Y).T (fun _ => u) lam 0 (D.par a) from he]
  | campo =>
    have e : (s:ℂ) * nucleo Y (x a) (x (D.par a)) =
        par (extremo Y D u (tipos Y D lam) a) (extremo Y D u (tipos Y D lam) (D.par a)) := by
      dsimp only [x]
      rw [escala,leeExtremo Y hf u lam hp,leeExtremo Y hf u lam hb]
    have he : nucleo Y (x (D.par a)) (x a) = nucleo Y (x a) (x (D.par a)) :=
      congrArg Complex.ofReal (simetriaTorres (separadas n Y.H.separa) s (x (D.par a)) (x a))
    dsimp only [pesoPar]
    rw [← e]
    dsimp only [x] at he ⊢
    cases h₁ : a.esNudo <;> cases h₂ : (D.par a).esNudo <;>
      simp only [entrada,ReinasTerna.Puerto.orienta,ht,h₁,h₂,signo,he,if_true] <;> ring

def peso (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) (μ : Fin D.m → Eje) :=
  ∏ a ∈ D.primeros, pesoPar Y D u μ a

theorem porEtiquetas (Y : DatosRama n s J p b B K r U L R C w)
    (hf : Forma D) (u : Fin n × Fin n) (lam : Fin D.m → ℤ)
    (hl : lam ∈ asignaciones (Balance.motor Y).T D u) :
    (s:ℂ)^D.k * paquete Y D u lam = peso Y D u (tipos Y D lam) := by
  have he : D.primeros.filter (fun a => D.tipo a = .campo) = enlaces D := by
    unfold Diagrama.primeros enlaces
    rw [filter_filter]
    exact filter_congr fun _ _ => and_comm
  have hc : (∏ a ∈ D.primeros, if D.tipo a = .campo then (s:ℂ) else 1) = (s:ℂ)^D.k := by
    rw [← prod_filter,he,prod_const]
    rfl
  dsimp only [paquete,peso]
  rw [← hc,← prod_mul_distrib]
  exact prod_congr rfl fun a ha => porPar Y hf u lam hl ha

open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (memAtomo)

/-- En el catálogo exterior los pares de tamaño dos son precisamente
pares fila-columna. Las vacantes sólo aparecen en las oblicuas. -/
theorem dosEjes (Y : DatosRama n s J p b B K r U L R C w)
    {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    (i ∈ ejesF n L ∧ j ∈ ejesC n L) ∨ (i ∈ ejesC n L ∧ j ∈ ejesF n L) := by
  have hne : i ≠ j := fun h => disjoint_left.mp Y.H.separa hi (h.symm ▸ hj)
  have hm := Y.H.pares i hi j hj
  have h2 : ({i,j} : Finset ℕ).card = 2 := by simp [hne]
  have hil := Y.H.filas hi
  have hjl := Y.H.cols hj
  rcases enCatalogo.mp hm with h|⟨a,ha,b,hb,he⟩
  · rcases (memAtomo.mp h).2 with ⟨x,y,he⟩|⟨k,_,_,he⟩
    · rw [he,cardCuatro] at h2
      contradiction
    · rw [he,card_singleton] at h2
      contradiction
  have hi' : i ∈ ({a,b} : Finset ℕ) := by rw [← he];simp
  have hj' : j ∈ ({a,b} : Finset ℕ) := by rw [← he];simp
  rw [mem_insert,mem_singleton] at hi' hj'
  rw [enFilas] at ha
  rw [enColumnas] at hb
  simp only [ejesF,ejesC,enFilas,enColumnas,hil,hjl,true_and]
  omega

theorem cubiertos (Y : DatosRama n s J p b B K r U L R C w) :
    ejesF n L ∪ ejesC n L ⊆ R ∪ C := by
  intro k hk
  by_contra hn
  simp only [mem_union,not_or] at hn
  simp only [mem_union,ejesF,ejesC,enFilas,enColumnas] at hk
  have hl : k ∈ L := hk.elim And.left And.left
  have hs := Y.H.vac k hl hn.1 hn.2
  have h : ({k} : Finset ℕ).card = 1 := card_singleton _
  rcases enCatalogo.mp hs with he|⟨i,hi,j,hj,he⟩
  · rcases (memAtomo.mp he).2 with ⟨i,j,he⟩|⟨l,hl,_,he⟩
    · rw [he,cardCuatro] at h
      contradiction
    have hh : k = l := singleton_inj.mp he
    omega
  have hne : i ≠ j := fun h => disjoint_left.mp (separacion n U) hi (h.symm ▸ hj)
  rw [he,card_insert_of_not_mem (by simp [hne]),card_singleton] at h
  contradiction

theorem completa {E F P Q : Finset ℕ} (hd : Disjoint E F)
    (hp : P ⊆ E) (hq : Q ⊆ F) (h : E ∪ F ⊆ P ∪ Q) :
    P = E ∧ Q = F := by
  constructor
  · refine Subset.antisymm hp fun i hi => ?_
    exact (mem_union.mp (h (mem_union_left _ hi))).resolve_right
      (fun he => disjoint_left.mp hd hi (hq he))
  · refine Subset.antisymm hq fun i hi => ?_
    exact (mem_union.mp (h (mem_union_right _ hi))).resolve_left
      (fun he => disjoint_left.mp hd (hp he) hi)

theorem ejes (Y : DatosRama n s J p b B K r U L R C w) :
    (R = ejesF n L ∧ C = ejesC n L) ∨ (C = ejesF n L ∧ R = ejesC n L) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by rw [Y.H.nr]; exact Y.hs)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < C.card by rw [Y.H.nc]; exact Y.hs)
  have hd : Disjoint (ejesF n L) (ejesC n L) := separacion n L
  rcases dosEjes Y hi hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine .inl (completa hd ?_ ?_ (cubiertos Y))
    · intro a ha
      exact ((dosEjes Y ha hj).resolve_right (fun e => disjoint_left.mp hd e.2 h₂)).1
    · intro a ha
      exact ((dosEjes Y hi ha).resolve_right (fun e => disjoint_left.mp hd h₁ e.1)).2
  · refine .inr (completa hd ?_ ?_ (by rw [union_comm C R]; exact cubiertos Y))
    · intro a ha
      exact ((dosEjes Y hi ha).resolve_left (fun e => disjoint_left.mp hd e.1 h₁)).2
    · intro a ha
      exact ((dosEjes Y ha hj).resolve_left (fun e => disjoint_left.mp hd h₂ e.2)).1

def natural (F : Fam) : Eje :=
  if F = .R then some true else if F = .C then some false else none

theorem canonico (Y : DatosRama n s J p b B K r U L R C w)
    {i j : Linea} (hi : i ∈ soporte n L) (hj : j ∈ soporte n L) :
    par (color Y i) (color Y j) = par (natural i.1) (natural j.1) := by
  unfold color
  rcases ejes Y with ⟨hR,hC⟩|⟨hC,hR⟩
  · rw [hR,hC]
    simp only [Extremos.filaSoporte hi,Extremos.columnaSoporte hi,Extremos.filaSoporte hj,
      Extremos.columnaSoporte hj,natural]
  · rw [hR,hC]
    simp only [Extremos.filaSoporte hi,Extremos.columnaSoporte hi,Extremos.filaSoporte hj,
      Extremos.columnaSoporte hj,natural]
    cases i.1 <;> cases j.1 <;> rfl

theorem tamEje (Y : DatosRama n s J p b B K r U L R C w)
    (F : Fam) (hf : Extremos.eje F) : ((Balance.motor Y).T.lineas F).card = s := by
  change (((soporte n L).filter (fun i => i.1 = F)).image Prod.snd).card = s
  rw [card_image_of_injOn]
  · have hn : (ejesF n L).card = s ∧ (ejesC n L).card = s := by
      rcases ejes Y with ⟨a,b⟩|⟨a,b⟩
      · rw [← a,← b,Y.H.nr,Y.H.nc]
        exact ⟨rfl,rfl⟩
      · rw [← a,← b,Y.H.nr,Y.H.nc]
        exact ⟨rfl,rfl⟩
    rcases hf with rfl|rfl
    · have he : (soporte n L).filter (fun i => i.1 = .R) = soporte n (ejesF n L) := by
        ext i
        have hsub : ejesF n L ⊆ L := fun _ h => (enFilas.mp h).1
        exact mem_filter.trans ⟨fun h => (Extremos.filaSoporte h.1).mpr h.2,fun h =>
          ⟨restringe n hsub h,(Extremos.filaSoporte (restringe n hsub h)).mp h⟩⟩
      rw [he,ReinasMetas.Exterior.cardinal,hn.1]
    · have he : (soporte n L).filter (fun i => i.1 = .C) = soporte n (ejesC n L) := by
        ext i
        have hsub : ejesC n L ⊆ L := fun _ h => (enColumnas.mp h).1
        exact mem_filter.trans ⟨fun h => (Extremos.columnaSoporte h.1).mpr h.2,fun h =>
          ⟨restringe n hsub h,(Extremos.columnaSoporte (restringe n hsub h)).mp h⟩⟩
      rw [he,ReinasMetas.Exterior.cardinal,hn.2]
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

theorem vive (_Y : DatosRama n s J p b B K r U L R C w)
    {u : Fin n × Fin n} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (F : Fam) : sitio u F ∈ soporte n L := by
  apply ReinasMetas.Exterior.restringe n (mem_filter.mp hu).2
  rw [nombresCasilla]
  cases F <;> simp [sitio,idx]

theorem viva (Y : DatosRama n s J p b B K r U L R C w)
    {u : Fin n × Fin n} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (hf : Forma D) (lam : Fin D.m → ℤ) (hl : lam ∈ asignaciones (Balance.motor Y).T D u)
    {a : Puerto} (ha : a ∈ D.Puertos) :
    let x := D.lineaP (Balance.motor Y).T (fun _ => u) lam 0 a
    x ∈ soporte n L ∧ x.1 = D.famP a := by
  cases a with
  | marca => simp [marca_mem,hf.marca] at ha
  | sitio i F =>
    simp only [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    exact ⟨vive Y hu F,rfl⟩
  | nudo k t =>
    have hk := ((nudo_mem _ _ _).mp ha).1
    simp only [Diagrama.lineaP,dif_pos hk]
    exact ⟨(Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.fam k,lam ⟨k,hk⟩)).mp
      (mem_filter.mp (Fintype.mem_piFinset.mp hl ⟨k,hk⟩)).1,rfl⟩

def arco (D : Diagrama) (a : Puerto) :=
  signo D a * (if D.tipo a = .campo then
    par (natural (D.famP a)) (natural (D.famP (D.par a))) else 1)

def contraccion (D : Diagrama) := ∏ a ∈ D.primeros, arco D a

theorem porFamilia (Y : DatosRama n s J p b B K r U L R C w)
    {u : Fin n × Fin n} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (hf : Forma D) (lam : Fin D.m → ℤ) (hl : lam ∈ asignaciones (Balance.motor Y).T D u) :
    (s:ℂ)^D.k * paquete Y D u lam = contraccion D := by
  rw [porEtiquetas Y hf u lam hl]
  refine prod_congr rfl fun a ha => ?_
  have hp := (mem_filter.mp ha).1
  have hq := (v_par hf.valida hp).1
  obtain ⟨hx,hy⟩ := viva Y hu hf lam hl hp
  obtain ⟨hx',hy'⟩ := viva Y hu hf lam hl hq
  dsimp only [pesoPar,arco]
  rw [← leeExtremo Y hf u lam hp,← leeExtremo Y hf u lam hq,canonico Y hx hx',hy,hy']

theorem forzoso (hf : Forma D) (hn : contraccion D ≠ 0) {k : ℕ}
    (hk : k < D.m) (hl : libre D k) : Extremos.eje (D.fam k) := by
  have hp := (nudo_mem D k 0).mpr ⟨hk,lt_of_lt_of_le (by decide : 0 < 3) (v_puertos hf.valida hk)⟩
  have ht := esCampo hf.valida hf.marca hl hp
  obtain ⟨hq,he,hne,hq'⟩ := v_par hf.valida hp
  by_contra ho
  have hfam : natural (D.famP (.nudo k 0)) = none := by
    have h : D.fam k ≠ .R ∧ D.fam k ≠ .C := not_or.mp ho
    simp [Diagrama.famP,natural,h.1,h.2]
  have h₁ : (Puerto.nudo k 0).orden ≠ (D.par (.nudo k 0)).orden :=
    fun e => hne (orden_inj e).symm
  apply hn
  unfold contraccion
  rcases Nat.lt_or_gt_of_ne h₁ with h|h
  · have hh : Puerto.nudo k 0 ∈ D.primeros := mem_filter.mpr ⟨hp,h⟩
    exact prod_eq_zero hh (by simp [arco,ht,hfam,par])
  · have hh : D.par (.nudo k 0) ∈ D.primeros := mem_filter.mpr ⟨hq,by rw [he];exact h⟩
    refine prod_eq_zero hh ?_
    unfold arco
    rw [if_pos (hq'.trans ht),he,hfam,simetria]
    simp [par]

theorem cuenta (Y : DatosRama n s J p b B K r U L R C w)
    {u : Fin n × Fin n} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (hf : Forma D) (hn : contraccion D ≠ 0) :
    (asignaciones (Balance.motor Y).T D u).card = s ^ D.f := by
  let T := (Balance.motor Y).T
  have he (k : Fin D.m) : (valores T D u k).card = if libre D k then s else 1 := by
    by_cases h : libre D k
    · simpa [valores,h] using tamEje Y (D.fam k) (forzoso hf hn k.isLt h)
    have hx : idx (D.fam k) u.1 u.2 ∈ T.lineas (D.fam k) :=
      (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (sitio u (D.fam k))).mpr
        (vive Y hu (D.fam k))
    have hw : valores T D u k = {idx (D.fam k) u.1 u.2} := by
      ext a
      simp only [valores,mem_filter,h,false_or,mem_singleton]
      exact and_iff_right_of_imp (fun e => e.symm ▸ hx)
    rw [hw,card_singleton,if_neg h]
  have hb : (univ.filter (fun k : Fin D.m => libre D k)).card = D.f := by
    have h : (univ.filter (fun k : Fin D.m => libre D k)).image Fin.val =
        (range D.m).filter (libre D) := by
      ext k
      constructor
      · intro hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
      · intro hk
        obtain ⟨hi,hf⟩ := mem_filter.mp hk
        exact mem_image.mpr ⟨⟨k,mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective,h]
    unfold Diagrama.f
    exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)
  rw [asignaciones,Fintype.card_piFinset,prod_congr rfl (fun k _ => he k),
    ← prod_filter,prod_const,hb]

theorem exacta (Y : DatosRama n s J p b B K r U L R C w)
    {u : Fin n × Fin n} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (hf : Forma D) (hr : D.rango = 2) :
    (s:ℂ) * etiquetas Y D u = contraccion D := by
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  apply mul_left_cancel₀ (pow_ne_zero D.f hs)
  rw [← mul_assoc,← pow_succ,← campos hf hr,recorte Y hf.valida,mul_sum,
    sum_congr rfl (fun lam hl => porFamilia Y hu hf lam hl),sum_const,nsmul_eq_mul]
  by_cases hn : contraccion D = 0
  · rw [hn,mul_zero,mul_zero]
  rw [cuenta Y hu hf hn,Nat.cast_pow]

/-- El catálogo de diagramas no depende del tablero. El tablero de
referencia sólo sirve para dar un nombre fijo a la suma finita. -/
def referencia := tablero 0 0 ∅

theorem universal (T : Tablero) : lista T = lista referencia := by
  ext D
  simp only [lista,mem_filter,(sumasFinitas 1 T).1.choose_spec.1,
    (sumasFinitas 1 referencia).1.choose_spec.1]

theorem exterior (T : Tablero) (hf : Forma D) :
    Paralelas.factor T D = Paralelas.factor referencia D := by
  simp [Paralelas.factor,Diagrama.pesoMarca,hf.marca]

def constante := ∑ D ∈ lista referencia, Paralelas.factor referencia D * contraccion D

def diagonal (Y : DatosRama n s J p b B K r U L R C w) :=
  ∑ u, ReinasRetorno.Marca.sitio Y u ^ 2

def precio (Y : DatosRama n s J p b B K r U L R C w) := constante * diagonal Y

theorem fisica (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) :
    (s:ℂ) * ReinasTerna.Vuelta.ordinarios (Balance.motor Y).etiquetas 2 =
      ((2*r:ℝ):ℂ)^2 * precio Y := by
  rw [fisicaBruta Y hN,mul_left_comm,precio,constante,universal,mul_sum,sum_mul]
  refine congrArg (((2*r:ℝ):ℂ)^2 * ·) (sum_congr rfl fun D hd => ?_)
  obtain ⟨hf,hr⟩ := catalogada hd
  rw [diagonal,mul_sum,mul_sum,exterior _ hf]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L
  · rw [← exacta Y hu hf hr]
    ring
  · simp [ReinasRetorno.Marca.sitio,hu]

theorem hastaCuatro {a : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n U) L) : a.card ≤ 4 := by
  rcases enCatalogo.mp (mem_filter.mp ha).1 with h|⟨i,_,j,_,rfl⟩
  · rcases (memAtomo.mp h).2 with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
    · rw [cardCuatro]
    · rw [card_singleton]; decide
  · have := card_insert_le i ({j} : Finset ℕ)
    rw [card_singleton] at this
    omega

def contacto (n : ℕ) (M : Finset ℕ) : ℂ :=
  ∑ u : Fin n × Fin n, if cuatro u.1 u.2 ⊆ M then 1 else 0

theorem porInterseccion (Y : DatosRama n s J p b B K r U L R C w) :
    let I := fibrasFila (catalogo n U) L
    let v := ReinasRetorno.Marca.masas Y
    diagonal Y = ∑ a ∈ I, ∑ e ∈ I, contacto n (a ∩ e) * v a * v e := by
  intro I v
  have he (u : Fin n × Fin n) (a : Finset ℕ) (ha : a ∈ I) : cuatro u.1 u.2 ⊆ a ↔ a = cuatro u.1 u.2 := by
    refine ⟨fun h => (eq_of_subset_of_card_le h ?_).symm,fun h => by rw [h]⟩
    rw [cardCuatro]
    exact hastaCuatro ha
  let f (u : Fin n × Fin n) (a e : Finset ℕ) :=
    (if cuatro u.1 u.2 ⊆ a ∩ e then (1:ℂ) else 0) * v a * v e
  have paso (u : Fin n × Fin n) :
      ReinasRetorno.Marca.sitio Y u ^ 2 = ∑ a ∈ I, ∑ e ∈ I, f u a e := by
    have aux (a) (ha : a ∈ I) (e) (he' : e ∈ I) : f u a e =
        (if a = cuatro u.1 u.2 then v a else 0) * (if e = cuatro u.1 u.2 then v e else 0) := by
      have hx : cuatro u.1 u.2 ⊆ a ∩ e ↔ a = cuatro u.1 u.2 ∧ e = cuatro u.1 u.2 :=
        ⟨fun h => ⟨(he u a ha).mp (h.trans inter_subset_left),
          (he u e he').mp (h.trans inter_subset_right)⟩,
          fun h => subset_inter ((he u a ha).mpr h.1) ((he u e he').mpr h.2)⟩
      unfold f
      simp only [hx]
      by_cases h : a = cuatro u.1 u.2 <;> by_cases h' : e = cuatro u.1 u.2 <;>
        simp [h,h']
    rw [sum_congr rfl (fun a ha => sum_congr rfl (aux a ha))]
    simp only [← mul_sum,← sum_mul]
    have hh : (∑ a ∈ I, if a = cuatro u.1 u.2 then v a else 0) =
        ReinasRetorno.Marca.sitio Y u := by
      simp [I,v,ReinasRetorno.Marca.sitio,ReinasRetorno.Marca.masas]
    rw [hh,pow_two]
  rw [diagonal,sum_congr rfl (fun u _ => paso u),sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [contacto,sum_mul,f]

set_option maxHeartbeats 320000

theorem unCruce {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n U) L)
    (he : e ∈ fibrasFila (catalogo n U) L) :
    contacto n (a ∩ e) = if (a ∩ e).card = 4 then 1 else 0 := by
  unfold contacto
  by_cases h : (a ∩ e).card = 4
  · rw [if_pos h]
    have h₁ : a ∩ e = a :=
      eq_of_subset_of_card_le inter_subset_left (by rw [h]; exact hastaCuatro ha)
    have h₂ : a.card = 4 := by rw [← h₁];exact h
    have hx : ∃ i j : Fin n, a = cuatro i j := by
      rcases enCatalogo.mp (mem_filter.mp ha).1 with hh|⟨i,_,j,_,rfl⟩
      · rcases (memAtomo.mp hh).2 with hh|⟨k,_,_,rfl⟩
        · exact hh
        · rw [card_singleton] at h₂
          contradiction
      · have := card_insert_le i ({j} : Finset ℕ)
        rw [card_singleton] at this
        omega
    obtain ⟨i,j,hij⟩ := hx
    rw [h₁,hij,sum_eq_single_of_mem (i,j) (mem_univ _)]
    · exact if_pos (Subset.refl _)
    intro u _ hn
    refine if_neg fun hu => hn ?_
    have hx := eq_of_subset_of_card_le hu (by rw [cardCuatro,cardCuatro])
    exact Prod.ext (ReinasTrayecto.cuatroIgual hx).1 (ReinasTrayecto.cuatroIgual hx).2
  rw [if_neg h]
  refine sum_eq_zero fun u _ => if_neg ?_
  intro hu
  have hi := card_le_card hu
  rw [cardCuatro] at hi
  have hb : (a ∩ e).card ≤ 4 := (card_le_card inter_subset_right).trans (hastaCuatro he)
  omega

theorem porPares (Y : DatosRama n s J p b B K r U L R C w) :
    let I := fibrasFila (catalogo n U) L
    let v := ReinasRetorno.Marca.masas Y
    precio Y = ∑ a ∈ I, ∑ e ∈ I,
      (if (a ∩ e).card = 4 then constante else 0) * v a * v e := by
  intro I v
  rw [precio,porInterseccion,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [unCruce ha he]
  split <;> ring

/-- Dos nudos libres ocuparían los seis extremos de campo. El propio
par de cada uno de esos extremos seguiría en el bloque de los nudos,
en contradicción con la conexión a los sitios. -/
theorem unLibre (hf : Forma D) (hr : D.rango = 2) : D.f ≤ 1 := by
  let F := (range D.m).filter (libre D)
  have hF : F.card = D.f := by
    unfold Diagrama.f
    exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)
  have hle : F.card ≤ D.m := (card_filter_le _ _).trans (card_range _).le
  have hm := limite hf hr
  have hk := campos hf hr
  by_contra h
  have hf' : F = range D.m := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range];omega)
  have todo (k : ℕ) (h : k < D.m) : libre D k := by
    have h' : k ∈ F := by rw [hf'];exact mem_range.mpr h
    exact (mem_filter.mp h').2
  let K := D.Puertos.filter fun p => D.tipo p = .campo
  let V := (range D.m ×ˢ range 3).image fun b => Puerto.nudo b.1 b.2
  have hV : V.card = D.m * 3 := by
    have hi : Function.Injective (fun b : ℕ × ℕ => Puerto.nudo b.1 b.2) :=
      fun _ _ e => Prod.ext (Puerto.nudo.inj e).1 (Puerto.nudo.inj e).2
    dsimp only [V]
    rw [card_image_of_injective _ hi,card_product,card_range,card_range]
  have hK : K.card ≤ 2*D.k := fn_campo hf.valida
  have he : V = K := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro p hp
    obtain ⟨⟨k,t⟩,hh,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    have h₃ := mem_range.mp h₁
    have hp' := (nudo_mem D k t).mpr
      ⟨h₃,lt_of_lt_of_le (mem_range.mp h₂) (v_puertos hf.valida h₃)⟩
    exact mem_filter.mpr ⟨hp',esCampo hf.valida hf.marca (todo k h₃) hp'⟩
  let Z : Set Vertice := {v | ∃ k, v = .nudo k}
  have cerrado (p) (hp : p ∈ D.Puertos) (hz : p.vertice ∈ Z) : (D.par p).vertice ∈ Z := by
    have hc : D.tipo p = .campo := by
      cases p with
      | nudo k t => exact esCampo hf.valida hf.marca (todo _ ((nudo_mem _ _ _).mp hp).1) hp
      | sitio => simp [Z,Puerto.vertice] at hz
      | marca => simp [Z,Puerto.vertice] at hz
    obtain ⟨hq,_,_,ht⟩ := v_par hf.valida hp
    have hx : D.par p ∈ K := mem_filter.mpr ⟨hq,ht.trans hc⟩
    rw [← he] at hx
    obtain ⟨⟨k,t⟩,_,h'⟩ := mem_image.mp hx
    rw [← h']
    exact ⟨k,rfl⟩
  have h0 : 0 < D.m := by omega
  have h₁ : Puerto.nudo 0 0 ∈ D.Puertos :=
    (nudo_mem _ _ _).mpr ⟨h0,lt_of_lt_of_le (by decide : 0 < 3) (v_puertos hf.valida h0)⟩
  have hq : 0 < D.q := by rw [hf.sitios];decide
  have hc := v_card hf.valida (i:=0) hq
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (D.dirs 0).card by omega)
  have hh := hf.conexo.2 Z cerrado ⟨_,h₁,0,rfl⟩ _ ((sitio_mem D 0 G).mpr ⟨hq,hG⟩)
  simp [Z,Puerto.vertice] at hh

end
end ReinasFisica.Ordinarios


