import ReinasNexos.Nudos
import ReinasNexos.Abiertas
import ReinasNexos.Catalogo

/-! Extracción marcada a dos sitios. El par de la marca se identifica
por su puerto menor antes de abrir los paquetes. La suma sobre posiciones
se reduce a una sola casilla, incluso con dos sitios ordinarios. -/
namespace ReinasTerna.Puerto
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 2600

variable {D : Diagrama} {T : Tablero} {X : Campos T}

def primero (D : Diagrama) : Puerto :=
  if Puerto.marca.orden < (D.par .marca).orden then .marca else D.par .marca

def apto (D : Diagrama) : Prop :=
  D.f = 0 ∧ D.k + D.xb + D.q = 3 ∧ ∀ i j, D.Mismo i j

def localiza (A : Ficha D) : Prop :=
  (∀ i, A.orden i = 0) ∧ Abiertas.perfil (primero D) A

theorem orientacion (hv : D.Valido) (hm : D.marca ≠ none) :
    (primero D ∈ enlaces D ↔ D.tipo .marca = .campo) ∧
    (primero D = .marca ∨ D.par (primero D) = .marca) := by
  have hp : Puerto.marca ∈ D.Puertos := by rw [marca_mem]; cases h : D.marca <;> simp_all
  obtain ⟨hp',hi,hn,ht⟩ := v_par hv hp
  unfold primero
  split
  · rename_i h
    exact ⟨by simp [enlaces,hp,h],Or.inl rfl⟩
  · rename_i h
    have hne : Puerto.marca.orden ≠ (D.par .marca).orden := fun e => hn (orden_inj e).symm
    have hlt : (D.par .marca).orden < Puerto.marca.orden := by omega
    exact ⟨by simp [enlaces,hp',ht,hi,hlt],Or.inr hi⟩

theorem cantidad (hv : D.Valido) (hm : D.marca ≠ none) (hk : D.k + D.xb + D.q = 3) :
    ((enlaces D).erase (primero D)).card + D.q = 2 := by
  have hp : D.marca.isSome = true := by cases h : D.marca <;> simp_all
  have he := (orientacion hv hm).1
  have hcard : (enlaces D).card = D.k := rfl
  cases ht : D.tipo .marca with
  | campo =>
    have h := he.mpr ht
    have := card_pos.mpr (show (enlaces D).Nonempty from ⟨_,h⟩)
    rw [card_erase_of_mem h]
    have : D.xb = 0 := by simp [Diagrama.xb,ht]
    omega
  | identidad =>
    have h : primero D ∉ enlaces D := fun hx => by
      have ht' := he.mp hx
      rw [ht] at ht'
      contradiction
    rw [erase_eq_of_not_mem h]
    have : D.xb = 1 := by simp [Diagrama.xb,ht,hp]
    omega

theorem detecta (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hm : D.marca ≠ none) (hq : 0 < D.q)
    (hg : gradoAuxiliar A = 1) (ha : sinExceso A) :
    apto D ∧ localiza A := by
  obtain ⟨_,hf,hk,_,hr⟩ := Nudos.ordinarios A hv hc hm hg ha.1 hq
  have hl := ha.1
  unfold reales at hl
  have ht := cantidad hv hm hk
  refine ⟨⟨hf,hk,?_⟩,fun i =>
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ha.2.1 i (mem_univ _),?_⟩
  · intro i j
    by_cases h : D.q = 2
    · exact (hr h).2 i j
    have e : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [e]
    exact mismo_refl _ _
  intro p hp
  unfold Abiertas.pasa
  by_cases h : D.q = 2
  · have he : p = primero D := by
      by_contra hn
      have := card_pos.mpr (show ((enlaces D).erase (primero D)).Nonempty from
        ⟨p,mem_erase.mpr ⟨hn,hp⟩⟩)
      omega
    rw [if_pos he]
    have hz : (∑ t ∈ enlaces D, longitud (A.cadena t)) = 0 :=
      show longitudTotal A = 0 by omega
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz p hp
  obtain ⟨_,_,F,_,G,_,_,hu,he,hu',ht'⟩ := Nudos.lazo A hv hc hm hg ha.1 (by omega)
  have hne : Puerto.sitio 0 F ≠ primero D := by
    intro e
    have ho := (orientacion hv hm).2
    rw [← e,he] at ho
    simp at ho
  have hsingle : (enlaces D).erase (primero D) = {Puerto.sitio 0 F} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,hu⟩))
      (by rw [card_singleton]; omega)).symm
  split
  · rename_i e
    have hsum : (∑ t ∈ enlaces D, longitud (A.cadena t)) = 1 :=
      show longitudTotal A = 1 by omega
    rw [← add_sum_erase _ _ hp,e,hsingle,sum_singleton,hu'] at hsum
    rw [e]
    omega
  · rename_i hn
    have hm' := mem_erase.mpr ⟨hn,hp⟩
    rw [hsingle,mem_singleton] at hm'
    exact ⟨by rw [hm',hu'],
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ha.2.2 p hp,by rw [hm',ht']⟩

theorem reconstruye (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none)
    (hd : apto D) (ha : localiza A) :
    (gradoSitios A,gradoAuxiliar A) = (2,1) ∧ sinExceso A := by
  have hp : Puerto.marca ∈ D.Puertos := by rw [marca_mem]; cases h : D.marca <;> simp_all
  have hj := cantidad hv hm hd.2.1
  have hz (h : primero D ∈ enlaces D) : longitud (A.cadena (primero D)) = 0 := by
    simpa [Abiertas.pasa] using ha.2 _ h
  have hrest (p) (h : p ∈ (enlaces D).erase (primero D)) :
      longitud (A.cadena p) = 1 ∧ (A.cadena p).sitios.sum = 0 ∧ tramos (A.cadena p) = ∅ := by
    simpa [Abiertas.pasa,(mem_erase.mp h).1] using ha.2 p (mem_of_mem_erase h)
  have hl : (∑ p ∈ (enlaces D).erase (primero D), longitud (A.cadena p)) + D.q = 2 := by
    rw [sum_congr rfl (fun p h => (hrest p h).1),sum_const,smul_eq_mul,mul_one]
    exact hj
  have ht : (∑ p ∈ (enlaces D).erase (primero D), (tramos (A.cadena p)).card) = 0 :=
    sum_eq_zero fun p h => by rw [(hrest p h).2.2,card_empty]
  have hlen : longitudTotal A + D.q = 2 := by
    unfold longitudTotal
    by_cases h : primero D ∈ enlaces D
    · rw [← add_sum_erase _ _ h,hz h,zero_add,hl]
    · rwa [erase_eq_of_not_mem h] at hl
  have hs : (∑ p ∈ enlaces D, (A.cadena p).sitios.sum) = 0 := by
    refine sum_eq_zero fun p h => ?_
    by_cases e : p = primero D
    · subst p
      rw [List.length_eq_zero_iff.mp (hz h),List.sum_nil]
    exact (hrest p (mem_erase.mpr ⟨e,h⟩)).2.1
  have ho : (∑ i, A.orden i) = 0 := sum_eq_zero fun i _ => ha.1 i
  have hg : gradoSitios A = 2 := by
    unfold gradoSitios
    simp only [sum_add_distrib,ho,hs,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      mul_one,zero_add,add_zero]
    exact (Nat.add_comm _ _).trans hlen
  have hf : (ReinasCorrespondencia.libres A).card = 0 :=
    Nat.eq_zero_of_le_zero ((Vacio.libresLe A hv).trans hd.1.le)
  refine ⟨Prod.ext hg ?_,(Nat.add_comm _ _).trans hlen,ho,hs⟩
  change gradoAuxiliar A = 1
  unfold gradoAuxiliar paresElementales
  rw [hf,Nat.sub_zero]
  by_cases h : primero D ∈ enlaces D
  · have hm' : Puerto.marca ∈ extremos A := by
      refine mem_filter.mpr ⟨hp,(orientacion hv hm).1.mp h,?_⟩
      have he := hz h
      unfold primero at he
      split at he
      · rename_i ho'
        rw [if_pos ho']
        simp [tramos,he]
      · rename_i ho'
        rw [if_neg ho']
        simp [tramos,he]
    rw [← add_sum_erase _ _ h,ht]
    simp [tramos,hz h,marcaIdentidad,hm']
  · have ht' : D.tipo .marca ≠ .campo := fun e => h ((orientacion hv hm).1.mpr e)
    have hn : Puerto.marca ∉ extremos A := fun e => ht' (mem_filter.mp e).2.1
    rw [erase_eq_of_not_mem h] at ht
    simp [ht,marcaIdentidad,hp,hn]

def lectura (E : Etiquetas X) (D : Diagrama) :=
  ∑ i ∈ (redAbierta X D).claves with localiza (fichasRed E D i), (redAbierta X D).peso i

theorem recorta (E : Etiquetas X) (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido ∧ d.Conexo ∧ d.marca ≠ none ∧ 0 < d.q) :
    Catalogo.suma E S = ∑ d ∈ S with apto d, lectura E d := by
  unfold Catalogo.suma
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hv,hc,hm,hq⟩ := hS d hd
  split
  · rename_i h
    unfold lectura
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨⟨hi,hg⟩,ha⟩,_⟩
      exact ⟨hi,(detecta _ hv hc hm hq (congrArg Prod.snd hg) ha).2⟩
    · rintro ⟨hi,ha⟩
      obtain ⟨hg,hs⟩ := reconstruye _ hv hm h ha
      exact ⟨⟨⟨hi,hg⟩,hs⟩,Or.inr ⟨hq,
        (Nudos.pagosOrdinarios _ hv hc (congrArg Prod.snd hg) hs.1 hq).2⟩⟩
  · rename_i h
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hi,ha⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact (h (detecta _ hv hc hm hq (congrArg Prod.snd (mem_filter.mp hi).2) ha).1).elim

section Productos

def sitioLeido (E : Etiquetas X) (F : Finset Fam) (i j : Fin T.n) :=
  ∑ b ∈ (X.sitio F i j).claves with E.sitio F i j b = 0, (X.sitio F i j).peso b

def parLeido (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    D.tipo p = .campo → Abiertas.pasa (primero D) p (leePuerto E D pos lam mu p a),
    (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      Abiertas.perfil (primero D) (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ D.primeros, parLeido E D pos lam mu p := by
  rw [← prod_attach D.primeros (parLeido E D pos lam mu),← univ_eq_attach]
  unfold parLeido
  rw [prod_univ_sum (fun p : D.primeros => (parAbierto X D pos lam mu p).claves.filter
    (fun a => D.tipo p = .campo → Abiertas.pasa (primero D) p (leePuerto E D pos lam mu p a)))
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
       Abiertas.perfil (primero D) (fichasRed E D ⟨pos,lam,mu,b,a⟩) := Iff.rfl
  rw [hiff]
  by_cases hb : J b <;>
    by_cases hp : Abiertas.perfil (primero D) (fichasRed E D ⟨pos,lam,mu,b,a⟩) <;>
    simp only [hb,hp,true_and,false_and,if_true,if_false,mul_zero,zero_mul,
      Paralelas.factor,mul_assoc,A,B]

/-- El filtro de la arista de sitio cuadrático es invariante al invertir
el camino. Sólo se invierten las entradas del núcleo en el modelo KS. -/
theorem reverso (v p : Puerto) (c : Cadena) :
    Abiertas.pasa v p (invierte c) ↔ Abiertas.pasa v p c := by
  have he := invierteExtremos c
  have hz (u : Cadena) (h : longitud u = 1) :
      tramos u = ∅ ↔ 0 ∉ tramos u ∧ 1 ∉ tramos u := by
    constructor
    · intro h'
      simp [h']
    · rintro ⟨h0,h1⟩
      refine eq_empty_of_forall_not_mem fun t ht => ?_
      have := mem_range.mp (mem_filter.mp ht).1
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact h0 ht
      · exact h1 ht
  have hs : (invierte c).sitios.sum = c.sitios.sum := List.sum_reverse _
  by_cases hl : longitud c = 1
  · have he' := he.2
    rw [he.1,hl] at he'
    simp only [Abiertas.pasa,he.1,hs,hz c hl,hz _ (he.1.trans hl),he'.1,he'.2]
    split <;> tauto
  · simp [Abiertas.pasa,he.1,hl]

def orienta (e : ℝ) (x y : Linea) (t : Tipo) (a b : Bool) (f : Linea → Linea → ℂ) : ℂ :=
  match t, a, b with
  | .identidad, _, _ => e
  | .campo, false, true => -1 * f x y
  | .campo, true, false => -1 * f y x
  | .campo, _, _ => f x y

theorem pesos (E : Etiquetas X) (v p : Puerto) (e : ℝ) (x y : Linea)
    (t : Tipo) (a b : Bool) :
    (∑ i ∈ (paqueteParZ (X:=X) e x y t a b).claves with
      t = .campo → Abiertas.pasa v p (codigoParZ E e x y t a b i),
      (paqueteParZ (X:=X) e x y t a b).peso i) =
    orienta e x y t a b (Abiertas.campoLeido E v p) := by
  cases t <;> cases a <;> cases b <;>
    simp [paqueteParZ,codigoParZ,atomoPaq,escalaPaq,orienta,Abiertas.campoLeido,
      reverso,mul_sum]

def entrada (T : Tablero) (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) (f : Linea → Linea → ℂ) :=
  orienta (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
    (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo f

theorem evalua (E : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
    parLeido E D pos lam mu p =
      entrada T D pos lam mu p (Abiertas.campoLeido E (primero D) p) :=
  pesos E (primero D) p (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
    (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo

end Productos

section Posiciones

theorem coincide {n : ℕ} {pos : Fin D.q → Fin n × Fin n}
    (hs : ct_S D pos) {i j : Fin D.q} (hm : D.Mismo i j) : pos i = pos j := by
  have h := ct_Y_mem D pos hs
  have h0 := h _ hm.1
  have h1 := h _ hm.2
  simp only [dif,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,ct_Y,ct_c0,ct_c1,sub_eq_zero] at h0 h1
  exact Prod.ext (Fin.ext (by exact_mod_cast h0)) (Fin.ext (by exact_mod_cast h1))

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
    simp [evalua,entrada,he',ht,orienta]
  rw [prod_eq_zero hp hz,mul_zero,mul_zero]

theorem casilla (E : Etiquetas X) (hv : D.Valido) (hq : 0 < D.q) (hd : apto D) :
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
  exact hn (mem_image.mpr ⟨pos i,mem_univ _,funext fun j => coincide hs (hd.2.2 i j)⟩)

end Posiciones

section Fisica
open ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina ReinasRamas
open ReinasMascara (cuatro)

theorem lineal (ρ : ℝ) (N : ℕ) (h : 0 < N) (y : Unit → ℂ → ℂ) :
    (∑ b ∈ (jetsPaq ρ N univ y).claves with b.1 = 0,
       (jetsPaq ρ N univ y).peso b) = (ρ:ℂ) * deriv (y ()) 0 := by
  rw [sum_filter]
  simp only [jetsPaq,sum_product,Fintype.sum_unique]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h)]
  · simp [escalon,jetSig,jetCero,dslope_same]
  · intro i _ hi
    simp [hi]

theorem cuadratica {ι : Type} (S A B : Finset Linea) (s ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ) (h : 0 < N) (x y : Linea) :
    Cadenas.pura S A B s ρ N I Y 1 x y =
      if x ∈ S ∧ y ∈ S then (ρ:ℂ) * DobleTraza.H I Y x y else 0 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · rw [if_pos ⟨hx,hy⟩,Cadenas.pesoPuro S A B s ρ N I Y 0 h,
      Cadenas.uno S A B s ρ N I Y h hx hy,pow_zero,one_mul]
  all_goals
    rw [Cadenas.pesoPuro S A B s ρ N I Y 0 h,Cadenas.prolongacion]
    simp [Cadenas.inicial,ReinasCorrespondencia.valorTorres,ite_mul,mul_ite,hx,hy]

variable {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def sitioFisico (Y : DatosRama n s J p b B K r U L R C w) (u : Fin n × Fin n) : ℂ :=
  if cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L
    then ((2*r:ℝ):ℂ) * dx (viva L Y.x) 0 (cuatro u.1 u.2)
    else 0

theorem sitioRama (Y : DatosRama n s J p b B K r U L R C w) (h : 0 < ordenInsercion J n)
    (F : Finset Fam) (u : Fin n × Fin n) :
    sitioLeido (Balance.motor Y).etiquetas F u.1 u.2 = sitioFisico Y u := by
  refine (lineal (2*r) _ h (sitio (catalogo n U) L (viva L Y.x) F u.1 u.2)).trans ?_
  simp only [sitio,sitioFisico,dx]
  split <;> simp

def campoFisico (Y : DatosRama n s J p b B K r U L R C w)
    (v a : Puerto) (x y : Linea) : ℂ :=
  if a = v then dTorres (soporte n R) (soporte n C) s x y
  else if x ∈ soporte n L ∧ y ∈ soporte n L then
    ((2*r:ℝ):ℂ) * Cuadrado.H n (catalogo n U) L (viva L Y.x) x y
  else 0

theorem campoRama (Y : DatosRama n s J p b B K r U L R C w) (h : 0 < ordenInsercion J n)
    (v a : Puerto) :
    Abiertas.campoLeido (Balance.motor Y).etiquetas v a = campoFisico Y v a := by
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  funext x y
  refine (Abiertas.localiza S A E s (2*r) N I W v a x y).trans ?_
  unfold campoFisico
  split
  · exact Paralelas.baseEq _ _ _ _ _ _ _ _ _ _
  · exact cuadratica S A E s (2*r) N I W h x y

/-- Quedan las líneas de nudo y de marca con los signos originales
de las identidades y de los pares orientados. -/
def peso (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama) :=
  let T := (Balance.motor Y).T
  ∑ u : Fin n × Fin n, ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
    ∑ mu ∈ D.lineasMarca T, Paralelas.factor T D *
      (sitioFisico Y u ^ D.q * ∏ a ∈ D.primeros,
        entrada T D (fun _ => u) lam mu a (campoFisico Y (primero D) a))

theorem enLineas (Y : DatosRama n s J p b B K r U L R C w) (h : 0 < ordenInsercion J n)
    (hv : D.Valido) (hq : 0 < D.q) (hd : apto D) :
    lectura (Balance.motor Y).etiquetas D = peso Y D := by
  rw [casilla _ hv hq hd]
  dsimp only [peso,termino]
  refine sum_congr rfl fun u _ => sum_congr rfl fun lam _ => sum_congr rfl fun mu _ => ?_
  have he (i : Fin D.q) :
      sitioLeido (Balance.motor Y).etiquetas (D.dirs i) u.1 u.2 = sitioFisico Y u :=
    sitioRama Y h _ u
  rw [prod_congr rfl (fun i _ => he i),prod_const,card_univ,Fintype.card_fin]
  simp only [evalua,campoRama Y h]

def lista (T : Tablero) := (sumasFinitas 1 T).2.choose.filter Nudos.lista
def sinSitio (T : Tablero) := (lista T).filter fun d => d.q = 0
def ordinarios (T : Tablero) := (lista T).filter fun d => 0 < d.q

def suma (Y : DatosRama n s J p b B K r U L R C w) :=
  ∑ d ∈ ordinarios (Balance.motor Y).T with apto d, peso Y d

theorem divide (E : Etiquetas X) :
    Catalogo.suma E (lista T) =
      Catalogo.suma E (sinSitio T) + Catalogo.suma E (ordinarios T) := by
  have he : ordinarios T = (lista T).filter fun d => ¬d.q = 0 := by
    ext d
    simp [ordinarios,Nat.pos_iff_ne_zero]
  rw [he]
  unfold Catalogo.suma sinSitio
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem fisica (Y : DatosRama n s J p b B K r U L R C w) (h : 0 < ordenInsercion J n) :
    let M := Balance.motor Y
    Catalogo.marca M = (s:ℂ) * (Catalogo.suma M.etiquetas (sinSitio M.T) + suma Y) := by
  intro M
  have hs : ∀ d ∈ ordinarios M.T, d.Valido ∧ d.Conexo ∧ d.marca ≠ none ∧ 0 < d.q := by
    intro d hd
    obtain ⟨hd,hq⟩ := mem_filter.mp hd
    obtain ⟨hv,hc,hm,_⟩ := ((sumasFinitas 1 M.T).2.choose_spec.1 d).mp (mem_filter.mp hd).1
    exact ⟨hv,hc,hm,hq⟩
  have he : Catalogo.suma M.etiquetas (ordinarios M.T) = suma Y := by
    rw [recorta _ _ hs]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd,ha⟩ := mem_filter.mp hd
    exact enLineas Y h (hs d hd).1 (hs d hd).2.2.2 ha
  change (s:ℂ) * Catalogo.suma M.etiquetas (lista M.T) = _
  rw [divide,he]

end Fisica

end
end ReinasTerna.Puerto
