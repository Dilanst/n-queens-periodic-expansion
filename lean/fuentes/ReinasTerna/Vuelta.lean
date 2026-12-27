import ReinasNexos.Resta

/-! B5. En el vacío sin sitios ordinarios, una vez descontadas las paralelas,
la ficha elige una única arista de retorno. Sumamos sus dos inserciones en
el orden de los puertos. Los otros enlaces conservan el campo elemental. -/
namespace ReinasTerna.Vuelta
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasNexos ReinasEmpareja ReinasRamas
open ReinasNexos.Paralelas (factor)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 2500

section Fichas
variable {D : Diagrama} {T : Tablero} {X : Campos T} {v p : Puerto}

structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  sinSitios : D.q = 0
  vacio : D.marca = none
  coste : D.coste = 1

def vueltas (D : Diagrama) := (enlaces D).filter fun v =>
  ∃ k t u, v = .nudo k t ∧ D.par v = .nudo k u

def pasa (v p : Puerto) (c : Cadena) : Prop :=
  if p = v then longitud c = 2 ∧ c.sitios.sum = 0 ∧ tramos c = ∅ else longitud c = 0

def perfil (v : Puerto) (A : Ficha D) : Prop :=
  ∀ p ∈ enlaces D, pasa v p (A.cadena p)

def visible (A : Ficha D) : Prop :=
  (gradoSitios A,gradoAuxiliar A) = (2,1) ∧ ¬(D.q = 0 ∧ Cadenas.Paralelas A) ∧
    DosSitios.sinExceso A ∧ Catalogo.soporte A

theorem campo (hf : Forma D) (hp : p ∈ D.Puertos) : D.tipo p = .campo := by
  cases h : D.tipo p with
  | campo => rfl
  | identidad =>
    have hn := (v_ident hf.valida hp h).2
    obtain ⟨k,t,he,_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hp
    obtain ⟨l,u,he',_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio (v_par hf.valida hp).1
    exact (hn ⟨by simp [he,Puerto.esNudo],by simp [he',Puerto.esNudo]⟩).elim

theorem todos (hf : Forma D) : enlaces D = D.primeros := by
  ext p
  constructor
  · intro h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  · intro h
    obtain ⟨hp,ho⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,campo hf hp,ho⟩

theorem principal (A : Ficha D) (hv : v ∈ enlaces D) (h : perfil v A) :
    longitud (A.cadena v) = 2 ∧ (A.cadena v).sitios.sum = 0 ∧ tramos (A.cadena v) = ∅ := by
  simpa only [pasa,if_pos rfl] using h v hv

theorem otros (A : Ficha D) (h : perfil v A) (hp : p ∈ enlaces D) (hne : p ≠ v) :
    longitud (A.cadena p) = 0 := by
  simpa only [pasa,if_neg hne] using h p hp

/-- En el nudo del retorno se pierde exactamente una libertad. -/
theorem borra (hf : Forma D) (A : Ficha D) {k t u : ℕ}
    (hv : Puerto.nudo k t ∈ enlaces D) (he : D.par (.nudo k t) = .nudo k u)
    (h : perfil (.nudo k t) A) : libres A = (range D.m).erase k := by
  ext l
  rw [ReinasCorrespondencia.libres,mem_filter,mem_erase]
  constructor
  · rintro ⟨hl,hh⟩
    refine ⟨?_,hl⟩
    rintro rfl
    obtain ⟨hp,ht,ho⟩ := mem_filter.mp hv
    have hz := (principal A hv h).2.2
    rcases hh t ((nudo_mem D _ t).mp hp).2 with hx | hx
    · simp [enCampo,ho,hz] at hx
    · simp [ht] at hx
  · rintro ⟨hlk,hl⟩
    refine ⟨hl,?_⟩
    intro a ha
    let p := Puerto.nudo l a
    have hp : p ∈ D.Puertos := (nudo_mem D l a).mpr ⟨mem_range.mp hl,ha⟩
    obtain ⟨hp',hi,hn,ht⟩ := v_par hf.valida hp
    have hc := campo hf hp
    change enCampo A p ∨ _
    refine Or.inl ⟨hc,?_⟩
    split
    next ho =>
      have hz := otros A h (p:=p) (mem_filter.mpr ⟨hp,hc,ho⟩) (by simp [p,hlk])
      simp [tramos,hz]
    next ho =>
      have ho' : (D.par p).orden < (D.par (D.par p)).orden := by
        rw [hi]
        have : p.orden ≠ (D.par p).orden := fun e => hn (orden_inj e).symm
        omega
      have hne : D.par p ≠ .nudo k t := by
        intro e
        rw [e,he] at hi
        exact hlk (Puerto.nudo.inj hi.symm).1
      have hz := otros A h (p:=D.par p) (mem_filter.mpr ⟨hp',ht.trans hc,ho'⟩) hne
      simp [tramos,hz]

theorem grado (hf : Forma D) (A : Ficha D) (hv : v ∈ vueltas D) (h : perfil v A) :
    gradoAuxiliar A = 1 := by
  obtain ⟨hv,k,t,u,rfl,he⟩ := mem_filter.mp hv
  have hk := ((nudo_mem D k t).mp (mem_filter.mp hv).1).1
  have hl := congrArg Finset.card (borra hf A hv he h)
  rw [card_erase_of_mem (mem_range.mpr hk),card_range] at hl
  have hp : paresElementales A = D.k - 1 := by
    have ht (p) (hp : p ∈ (enlaces D).erase (.nudo k t)) : (tramos (A.cadena p)).card = 1 := by
      simp [tramos,otros A h (mem_of_mem_erase hp) (mem_erase.mp hp).1]
    rw [paresElementales,← add_sum_erase _ _ hv,(principal A hv h).2.2,card_empty,
      sum_congr rfl ht,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hv,zero_add]
    rfl
  have hm : marcaIdentidad A = ∅ := by simp [marcaIdentidad,marca_mem,hf.vacio]
  have hj := hf.coste
  have hq := hf.sinSitios
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hd : D.f = D.m := by simp [Diagrama.f,hq]
  have hb : D.xb = 0 := by simp [Diagrama.xb,hf.vacio]
  rw [Diagrama.coste] at hj
  rw [gradoAuxiliar,hm,card_empty]
  omega

theorem dePerfil (hf : Forma D) (A : Ficha D) (hv : v ∈ vueltas D) (h : perfil v A) :
    visible A := by
  have hg := grado hf A hv h
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  obtain ⟨hl,hs,ht⟩ := principal A hv h
  have hq := hf.sinSitios
  have hs' (p) (hp : p ∈ enlaces D) : (A.cadena p).sitios.sum = 0 := by
    by_cases e : p = v
    · subst p
      exact hs
    rw [List.length_eq_zero_iff.mp (otros A h hp e),List.sum_nil]
  have hz : (∑ i, A.orden i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have := i.isLt
    omega
  have ha : (∑ p ∈ enlaces D, longitud (A.cadena p)) = 2 := by
    rw [sum_eq_single_of_mem v hv (fun p hp hne => otros A h hp hne),hl]
  have hg' : gradoSitios A = 2 := by
    simp only [gradoSitios,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      hz,hq,ha,sum_eq_zero hs',zero_mul,zero_add,add_zero]
  refine ⟨by rw [hg',hg],?_,⟨by rw [DosSitios.reales,hq,zero_add]; exact ha,hz,sum_eq_zero hs'⟩,
    .inl ⟨hq,.inl ⟨v,hv,hl,ht,fun _ hp hn => otros A h hp hn,he⟩⟩⟩
  rintro ⟨_,_,_,_,_,hc,_⟩
  obtain ⟨k,t,u,rfl,he⟩ := he
  obtain ⟨i,j,a,b,hi,hj,hne,_⟩ := hc _ hv
  rw [he] at hj
  exact hne ((Puerto.nudo.inj hi).1.symm.trans (Puerto.nudo.inj hj).1)

theorem deVisible (hf : Forma D) (A : Ficha D) (h : visible A) :
    ∃! v, v ∈ vueltas D ∧ perfil v A := by
  obtain ⟨_,hn,hs,hsu⟩ := h
  have hr : Cadenas.Retorno A := by
    rcases hsu with ⟨hq,hc⟩|⟨hq,_⟩
    · exact hc.resolve_right (fun hp => hn ⟨hq,hp⟩)
    · have := hf.sinSitios
      omega
  obtain ⟨v,hv,hl,ht,hz,he⟩ := hr
  refine ⟨v,⟨mem_filter.mpr ⟨hv,he⟩,?_⟩,?_⟩
  · intro p hp
    unfold pasa
    split
    next e =>
      subst p
      exact ⟨hl,(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs.2.2 v hv,ht⟩
    next e => exact hz p hp e
  · rintro p ⟨hp,h⟩
    have hp' := (mem_filter.mp hp).1
    by_contra he'
    have := (principal A hp' h).1
    have := hz p hp' he'
    omega

def pieza (E : Etiquetas X) (D : Diagrama) (v : Puerto) : ℂ :=
  ∑ i ∈ (redAbierta X D).claves with perfil v (fichasRed E D i), (redAbierta X D).peso i

theorem separa (E : Etiquetas X) (hf : Forma D) :
    Resta.resto E D = ∑ v ∈ vueltas D, pieza E D v := by
  unfold Resta.resto pieza
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let A := fichasRed E D i
  by_cases h : grados (fichasRed E) D i = (2,1) ∧
      ¬(D.q = 0 ∧ Cadenas.Paralelas A) ∧ DosSitios.sinExceso A ∧ Catalogo.soporte A
  · obtain ⟨v,⟨hm,hp⟩,hu⟩ := deVisible hf A h
    rw [if_pos h,sum_eq_single_of_mem v hm,if_pos hp]
    intro p hm' hn
    exact if_neg (fun h => hn (hu p ⟨hm',h⟩))
  · rw [if_neg h]
    exact (sum_eq_zero fun p hp => if_neg (fun he => h (dePerfil hf A hp he))).symm

def lee (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) : ℂ :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    pasa v p (leePuerto E D pos lam mu p a), (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hf : Forma D) (b : ∀ i : Fin D.q,
    (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ enlaces D, lee E D v pos lam mu p := by
  rw [todos hf,← prod_attach D.primeros (lee E D v pos lam mu),← univ_eq_attach]
  refine Abiertas.filtroProducto (fun p : D.primeros => parAbierto X D pos lam mu p)
    (fun p a => pasa v p (leePuerto E D pos lam mu p a)) _ ?_
  intro a
  unfold perfil
  rw [todos hf]
  have hh (p) (hp : p ∈ D.primeros) :
      (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
        leePuerto E D pos lam mu p (a ⟨p,hp⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp]
  constructor
  · intro h p
    rw [← hh p p.property]
    exact h p p.property
  · intro h p hp
    rw [hh p hp]
    exact h ⟨p,hp⟩

theorem desarma (E : Etiquetas X) (hf : Forma D) (v : Puerto) :
    pieza E D v =
      ∑ pos : Fin D.q → Fin T.n × Fin T.n,
        ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
          factor T D * ∏ p ∈ enlaces D, lee E D v pos lam 0 p := by
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have hi := i.isLt; have := hf.sinSitios; omega⟩
  unfold pieza
  rw [sum_filter]
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => ?_
  rw [show D.lineasMarca T = {0} by simp [Diagrama.lineasMarca,hf.vacio],sum_singleton]
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  let B := fun p : D.primeros => parAbierto X D pos lam 0 p
  simp only [terminoAbierto,escalaPaq,cruzaPaq,sum_product]
  calc
    _ = ∑ b ∈ (prodPaq A).claves, factor T D * ((prodPaq A).peso b *
        (∑ a ∈ (prodPaq B).claves with perfil v (fichasRed E D ⟨pos,lam,0,b,a⟩),
          (prodPaq B).peso a)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_filter,mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp [factor,mul_assoc,A,B]
    _ = _ := by
      have he (b : (prodPaq A).indice) :
          (∑ a ∈ (prodPaq B).claves with perfil v (fichasRed E D ⟨pos,lam,0,b,a⟩),
            (prodPaq B).peso a) = ∏ p ∈ enlaces D, lee E D v pos lam 0 p :=
        extrae E D v pos lam 0 hf b
      simp_rw [he]
      rw [← mul_sum,Abiertas.sinSitios]

def campoLeido (E : Etiquetas X) (v p : Puerto) (x y : Linea) :=
  ∑ a ∈ (X.campo x y).claves with pasa v p (E.campo x y a), (X.campo x y).peso a

theorem campoKK (E : Etiquetas X) (v p : Puerto) (e : ℝ) (x y : Linea)
    (t : Tipo) (a b : Bool) (ht : t = .campo) (ha : a = true) (hb : b = true) :
    (∑ i ∈ (paqueteParZ (X:=X) e x y t a b).claves with
        pasa v p (codigoParZ E e x y t a b i),
      (paqueteParZ (X:=X) e x y t a b).peso i) = campoLeido E v p x y := by
  subst t a b
  rfl

theorem leeNudos (E : Etiquetas X) (hf : Forma D) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (hp : p ∈ enlaces D) :
    lee E D v pos lam 0 p =
      campoLeido E v p (D.lineaP T pos lam 0 p) (D.lineaP T pos lam 0 (D.par p)) := by
  obtain ⟨hp,ht,_⟩ := mem_filter.mp hp
  have hn (q) (hq : q ∈ D.Puertos) : q.esNudo = true := by
    obtain ⟨k,t,rfl,_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hq
    rfl
  exact campoKK E v p (D.entrada T pos lam 0 p) (D.lineaP T pos lam 0 p)
    (D.lineaP T pos lam 0 (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
    ht (hn _ hp) (hn _ (v_par hf.valida hp).1)

/-- El número de sitios ordinarios no puede exceder de dos. -/
theorem descarta (E : Etiquetas X) (D : Diagrama) (hq : 2 < D.q) :
    Resta.resto E D = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have h := (mem_filter.mp hi).2.2.2.1.1
  unfold DosSitios.reales at h
  omega

def ordinarios (E : Etiquetas X) (q : ℕ) : ℂ :=
  ∑ d ∈ (sumasFinitas 1 T).1.choose with d.q = q, Resta.resto E d

theorem tres (E : Etiquetas X) :
    (∑ d ∈ (sumasFinitas 1 T).1.choose, Resta.resto E d) =
      ordinarios E 0 + ordinarios E 1 + ordinarios E 2 := by
  unfold ordinarios
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : 2 < d.q
  · simp [descarta E d h]
  rcases (show d.q = 0 ∨ d.q = 1 ∨ d.q = 2 by omega) with e|e|e <;> simp [e]

end Fichas

section Fisica
open ReinasRecorte ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina

theorem localiza {ι : Type} (S A B : Finset Linea) (s ρ : ℝ) (N : ℕ)
    (I : Finset ι) (W : Linea → Linea → ι → ℂ → ℂ) (v p : Puerto) (x y : Linea) :
    let P := arista S (eTorres A B s) (pTorres A B s) (hPaq ρ N I W) N x y
    let J := leeArista S (eTorres A B s) (tramosTorres A B s) (Cadenas.indiceH ρ N I W) N x y
    (∑ i ∈ P.claves with pasa v p (J i), P.peso i) =
      (if p = v then Cadenas.pura S A B s ρ N I W 2 else Paralelas.base S A B s ρ N I W) x y := by
  intro P J
  by_cases h : p = v
  · rw [if_pos h]
    refine sum_congr (filter_congr ?_) fun _ _ => rfl
    intro i _
    rw [pasa,if_pos h]
  · rw [if_neg h]
    refine sum_congr (filter_congr ?_) fun _ _ => rfl
    intro i _
    rw [pasa,if_neg h]

variable {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ} {d : Diagrama} {v : Puerto}

def peso (Y : DatosRama n s J p b B K r D L R C w) (d : Diagrama)
    (v : Puerto) (x : Puerto → Linea) : ℂ :=
  let H := Cuadrado.H n (catalogo n D) L (viva L Y.x)
  (-(((2*r:ℝ):ℂ)^2) * ∑ j ∈ soporte n L, H (x v) j * H j (x v)) *
    ∏ t ∈ (enlaces d).erase v, (dTorres (soporte n R) (soporte n C) s (x t) (x (d.par t)) : ℂ)

theorem contrae (Y : DatosRama n s J p b B K r D L R C w) (h : 2 ≤ ordenInsercion J n)
    (hf : Forma d) (hv : v ∈ vueltas d)
    (pos : Fin d.q → Fin (Balance.motor Y).T.n × Fin (Balance.motor Y).T.n)
    (lam : Fin d.m → ℤ)
    (hl : lam ∈ Fintype.piFinset (fun k : Fin d.m => (Balance.motor Y).T.lineas (d.fam k))) :
    (∏ t ∈ enlaces d, lee (Balance.motor Y).etiquetas d v pos lam 0 t) =
      peso Y d v (d.lineaP (Balance.motor Y).T pos lam 0) := by
  let M := Balance.motor Y
  let S := soporte n L
  let A := soporte n R
  let B := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n D) L
  let W := columnasGram (columna n) (viva L Y.x)
  let x := d.lineaP M.T pos lam 0
  have e (t : Puerto) (ht : t ∈ enlaces d) :
      lee M.etiquetas d v pos lam 0 t =
      (if t = v then Cadenas.pura S A B s (2*r) N I W 2
        else Paralelas.base S A B s (2*r) N I W) (x t) (x (d.par t)) := by
    rw [leeNudos M.etiquetas hf v pos lam ht]
    exact localiza S A B s (2*r) N I W v t (x t) (x (d.par t))
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hx : x (d.par v) = x v := by
    obtain ⟨k,t,u,rfl,he⟩ := he
    simp [x,he,Diagrama.lineaP]
  have hm : (0:ℤ) ∈ d.lineasMarca M.T := by simp [Diagrama.lineasMarca,hf.vacio]
  have hline : x v ∈ S := (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (x v)).mp
    (Extremos.lineaViva (T:=M.T) hf.sinSitios pos (Fintype.mem_piFinset.mp hl) hm
      (mem_filter.mp hv).1).2
  rw [← mul_prod_erase _ _ hv,e v hv,if_pos rfl,hx,Cadenas.vueltaPura S A B s (2*r) N I W h hline]
  dsimp only [peso]
  refine congrArg (fun z : ℂ =>
    (-(((2*r:ℝ):ℂ)^2) * ∑ j ∈ S, DobleTraza.H I W (x v) j * DobleTraza.H I W j (x v)) * z) ?_
  refine prod_congr rfl fun t ht => ?_
  rw [e t (mem_of_mem_erase ht),if_neg (mem_erase.mp ht).1,Paralelas.baseEq]

def diagrama (Y : DatosRama n s J p b B K r D L R C w) (d : Diagrama) :=
  let M := Balance.motor Y
  ∑ v ∈ vueltas d, ∑ pos : Fin d.q → Fin M.T.n × Fin M.T.n,
    ∑ lam ∈ Fintype.piFinset (fun k : Fin d.m => M.T.lineas (d.fam k)),
      factor M.T d * peso Y d v (d.lineaP M.T pos lam 0)

/-- El factor de cada diagrama se mantiene fuera de la contracción. -/
theorem enDiagrama (Y : DatosRama n s J p b B K r D L R C w) (h : 2 ≤ ordenInsercion J n)
    (hf : Forma d) : Resta.resto (Balance.motor Y).etiquetas d = diagrama Y d := by
  rw [separa _ hf]
  refine sum_congr rfl fun v hv => ?_
  rw [desarma _ hf]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam hl => ?_
  exact congrArg (factor (Balance.motor Y).T d * ·) (contrae Y h hf hv pos lam hl)

def retorno (Y : DatosRama n s J p b B K r D L R C w) :=
  ∑ d ∈ Resta.sinSitio (Balance.motor Y).T, diagrama Y d

theorem cero (Y : DatosRama n s J p b B K r D L R C w) (h : 2 ≤ ordenInsercion J n) :
    ordinarios (Balance.motor Y).etiquetas 0 = retorno Y := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hq⟩ := mem_filter.mp hd
  obtain ⟨hv,_,hm,hj⟩ := ((sumasFinitas 1 (Balance.motor Y).T).1.choose_spec.1 d).mp hd
  exact enDiagrama Y h ⟨hv,hq,hm,by simpa using hj⟩

def vacio (Y : DatosRama n s J p b B K r D L R C w) :=
  let E := (Balance.motor Y).etiquetas
  (s:ℂ) * (Resta.lineas Y + (retorno Y + ordinarios E 1 + ordinarios E 2))

theorem fisica (Y : DatosRama n s J p b B K r D L R C w) (h : 2 ≤ ordenInsercion J n) :
    Resta.vacio Y = vacio Y := by
  dsimp only [Resta.vacio,vacio]
  rw [tres,cero Y h]

end Fisica
end
end ReinasTerna.Vuelta
