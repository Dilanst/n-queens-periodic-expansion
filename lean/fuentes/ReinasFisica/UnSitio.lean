import ReinasRetorno

/-! B5. Vacío de un solo sitio ordinario. La segunda inserción ocupa
exactamente un enlace y conserva las libertades de la red comprimida. -/
namespace ReinasFisica.UnSitio
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior hiding sitio
open ReinasRefina ReinasRamas
open ReinasMascara (cuatro cardCuatro)
open ReinasTerna.Puerto (sitioLeido entrada campoFisico sitioFisico)
open ReinasRetorno.Marca (indices lineas sitio)
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 4500000
set_option maxRecDepth 2600

variable {D : Diagrama} {T : Tablero} {X : Campos T} {v : Puerto}
variable {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  vacio : D.marca = none
  uno : D.q = 1
  coste : D.coste = 1

theorem cantidad (h : Forma D) : D.k = D.f + 2 := by
  have hq := h.uno
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hj := h.coste
  have hb : D.xb = 0 := by simp [Diagrama.xb,h.vacio]
  unfold Diagrama.coste at hj
  omega

theorem sinMarca (h : Forma D) {a : Puerto} (ha : a ∈ D.Puertos) : a ≠ .marca := by
  rintro rfl
  simp [marca_mem,h.vacio] at ha

def clave (v a : Puerto) := if a = v then Puerto.marca else a

def perfil (v : Puerto) (A : Ficha D) :=
  ∀ a ∈ enlaces D, Abiertas.pasa (clave v a) a (A.cadena a)

def localiza (v : Puerto) (A : Ficha D) :=
  (∀ i, A.orden i = 0) ∧ perfil v A

def intactos (D : Diagrama) (v : Puerto) :=
  (range D.m).filter fun k => ∀ t < D.puertos k,
    D.tipo (.nudo k t) = .campo ∧ Puerto.nudo k t ≠ v ∧ D.par (.nudo k t) ≠ v

def permitidos (D : Diagrama) :=
  (enlaces D).filter fun v => (intactos D v).card = D.f

theorem selector (h : Forma D) (A : Ficha D) {a : Puerto} (ha : a ∈ enlaces D) :
    Abiertas.pasa (clave v a) a (A.cadena a) ↔
      if a = v then longitud (A.cadena a) = 1 ∧ (A.cadena a).sitios.sum = 0 ∧
        tramos (A.cadena a) = ∅ else longitud (A.cadena a) = 0 := by
  have hn := sinMarca h (mem_filter.mp ha).1
  by_cases e : a = v
  · subst v
    simp [clave,Abiertas.pasa,hn]
  · simp [clave,Abiertas.pasa,e]

theorem lecturaLibre (h : Forma D) (A : Ficha D) (hv : v ∈ enlaces D)
    (ha : perfil v A) : ReinasCorrespondencia.libres A = intactos D v := by
  have hh (a) (hm : a ∈ enlaces D) :
      (0 ∈ tramos (A.cadena a) ↔ a ≠ v) ∧
      (longitud (A.cadena a) ∈ tramos (A.cadena a) ↔ a ≠ v) := by
    have hp := (selector h A hm).mp (ha a hm)
    split at hp
    · rename_i e
      subst a
      simp [hp.2.2]
    · rename_i e
      simp [tramos,hp,e]
  have he (a) (hm : a ∈ D.Puertos) :
      enCampo A a ↔ D.tipo a = .campo ∧ a ≠ v ∧ D.par a ≠ v := by
    obtain ⟨hp,hi,hn,ht⟩ := v_par h.valida hm
    obtain ⟨_,_,ho⟩ := mem_filter.mp hv
    unfold enCampo
    refine and_congr_right fun hc => ?_
    split
    · rename_i hu
      have hx : D.par a ≠ v := by
        intro e
        rw [← e,hi] at ho
        omega
      rw [(hh a (mem_filter.mpr ⟨hm,hc,hu⟩)).1,and_iff_left hx]
    · rename_i hu
      have hx : a ≠ v := fun e => hu (e.symm ▸ ho)
      have hr : (D.par a).orden < (D.par (D.par a)).orden := by
        rw [hi]
        have : a.orden ≠ (D.par a).orden := fun e => hn (orden_inj e).symm
        omega
      rw [(hh _ (mem_filter.mpr ⟨hp,ht.trans hc,hr⟩)).2,and_iff_right hx]
  ext k
  rw [ReinasCorrespondencia.libres,intactos,mem_filter,mem_filter]
  refine and_congr_right fun hk => forall_congr' fun t => forall_congr' fun ht => ?_
  have hp := (nudo_mem D k t).mpr ⟨mem_range.mp hk,ht⟩
  rw [he _ hp]
  simp [sinMarca h (v_par h.valida hp).1]

def visible (A : Ficha D) :=
  (gradoSitios A,gradoAuxiliar A) = (2,1) ∧
    ¬(D.q = 0 ∧ Cadenas.Paralelas A) ∧ sinExceso A ∧ Catalogo.soporte A

theorem principal (h : Forma D) (A : Ficha D) (hv : v ∈ enlaces D) (ha : perfil v A) :
    longitud (A.cadena v) = 1 ∧ (A.cadena v).sitios.sum = 0 ∧ tramos (A.cadena v) = ∅ := by
  simpa using (selector h A hv).mp (ha v hv)

theorem otros (h : Forma D) (A : Ficha D) (ha : perfil v A)
    {a : Puerto} (hp : a ∈ enlaces D) (hn : a ≠ v) : longitud (A.cadena a) = 0 := by
  simpa [hn] using (selector h A hp).mp (ha a hp)

theorem reconstruye (h : Forma D) (A : Ficha D) (hv : v ∈ permitidos D)
    (ha : localiza v A) : visible A := by
  have hq := h.uno
  obtain ⟨hv,hf⟩ := mem_filter.mp hv
  have hl := lecturaLibre h A hv ha.2
  have hlib := (congrArg Finset.card hl).trans hf
  obtain ⟨h₁,h₂,h₃⟩ := principal h A hv ha.2
  have he (a) (hp : a ∈ (enlaces D).erase v) : (tramos (A.cadena a)).card = 1 := by
    simp [tramos,otros h A ha.2 (mem_of_mem_erase hp) (mem_erase.mp hp).1]
  have hx : paresElementales A = D.k - 1 := by
    rw [paresElementales,← add_sum_erase _ _ hv,h₃,card_empty,sum_congr rfl he,
      sum_const,smul_eq_mul,mul_one,card_erase_of_mem hv,zero_add]
    rfl
  have hb : marcaIdentidad A = ∅ := by simp [marcaIdentidad,marca_mem,h.vacio]
  have hk := cantidad h
  have hg : gradoAuxiliar A = 1 := by
    rw [gradoAuxiliar,hb,card_empty,hlib,hx]
    omega
  have ht : (∑ a ∈ enlaces D, longitud (A.cadena a)) = 1 := by
    rw [sum_eq_single_of_mem v hv (fun a hp hn => otros h A ha.2 hp hn),h₁]
  have hs : (∑ a ∈ enlaces D, (A.cadena a).sitios.sum) = 0 := by
    refine sum_eq_zero fun a hp => ?_
    by_cases e : a = v
    · exact e.symm ▸ h₂
    rw [List.length_eq_zero_iff.mp (otros h A ha.2 hp e),List.sum_nil]
  have ho : (∑ i, A.orden i) = 0 := sum_eq_zero fun i _ => ha.1 i
  have h2 : gradoSitios A = 2 := by
    simp only [gradoSitios,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      ho,hq,ht,hs,mul_one,zero_add,add_zero]
  refine ⟨Prod.ext h2 hg,fun h' => by have := h'.1; omega,
    ⟨by rw [reales,longitudTotal,hq,ht],ho,hs⟩,.inr ⟨by omega,hlib,?_,?_,fun h' => by omega⟩⟩
  · simp [Diagrama.xb,h.vacio,hb]
  · rw [longitudTotal,ht,hx]
    omega

theorem detecta (h : Forma D) (A : Ficha D) (ha : visible A) :
    ∃! v, v ∈ permitidos D ∧ localiza v A := by
  obtain ⟨_,_,⟨hr,ho,hs⟩,⟨hq,_⟩|⟨_,hf,_,hk,_⟩⟩ := ha
  · have := h.uno
    omega
  have hl : longitudTotal A = 1 := by rw [reales,h.uno] at hr; omega
  obtain ⟨v,hv,he,ht⟩ := unica A hl
  have hz : tramos (A.cadena v) = ∅ := card_eq_zero.mp (by omega)
  have hh : (∑ a ∈ (enlaces D).erase v, longitud (A.cadena a)) = 0 := by
    unfold longitudTotal at hl
    rw [← add_sum_erase _ _ hv,he] at hl
    omega
  have hp : perfil v A := by
    intro a ha
    rw [selector h A ha]
    split
    · rename_i e
      rw [e]
      exact ⟨he,(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs v hv,hz⟩
    · exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hh a
        (mem_erase.mpr ⟨by assumption,ha⟩)
  refine ⟨v,⟨mem_filter.mpr ⟨hv,by rwa [← lecturaLibre h A hv hp]⟩,fun i =>
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ho i (mem_univ _),hp⟩,?_⟩
  rintro a ⟨ha,hp'⟩
  by_contra hn
  have := (principal h A (mem_filter.mp ha).1 hp'.2).1
  have := otros h A hp (mem_filter.mp ha).1 hn
  omega

def lectura (E : Etiquetas X) (D : Diagrama) (v : Puerto) :=
  ∑ i ∈ (redAbierta X D).claves with localiza v (fichasRed E D i), (redAbierta X D).peso i

theorem separa (E : Etiquetas X) (h : Forma D) :
    Resta.resto E D = ∑ v ∈ permitidos D, lectura E D v := by
  unfold Resta.resto lectura
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let A := fichasRed E D i
  by_cases h' : grados (fichasRed E) D i = (2,1) ∧
      ¬(D.q = 0 ∧ Cadenas.Paralelas A) ∧ sinExceso A ∧ Catalogo.soporte A
  · obtain ⟨v,⟨hm,hp⟩,hu⟩ := detecta h A h'
    rw [if_pos h',sum_eq_single_of_mem v hm,if_pos hp]
    exact fun a ha hn => if_neg (fun h => hn (hu a ⟨ha,h⟩))
  · rw [if_neg h']
    exact (sum_eq_zero fun a ha => if_neg (fun he => h' (reconstruye h A ha he))).symm

def parLeido (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    D.tipo p = .campo → Abiertas.pasa (clave v p) p (leePuerto E D pos lam mu p a),
    (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ D.primeros, parLeido E D v pos lam mu p := by
  rw [← prod_attach D.primeros (parLeido E D v pos lam mu),← univ_eq_attach]
  unfold parLeido
  rw [prod_univ_sum (fun p : D.primeros => (parAbierto X D pos lam mu p).claves.filter
    (fun a => D.tipo p = .campo → Abiertas.pasa (clave v p) p (leePuerto E D pos lam mu p a)))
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

def termino (E : Etiquetas X) (D : Diagrama) (v : Puerto) (pos : Fin D.q → Fin T.n × Fin T.n) :=
  ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
    ∑ mu ∈ D.lineasMarca T, Paralelas.factor T D *
      ((∏ i : Fin D.q, sitioLeido E (D.dirs i) (pos i).1 (pos i).2) *
       ∏ p ∈ D.primeros, parLeido E D v pos lam mu p)

theorem desarma (E : Etiquetas X) (D : Diagrama) (v : Puerto) :
    lectura E D v = ∑ pos, termino E D v pos := by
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
  rw [← extrae E D v pos lam mu b,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hiff : localiza v (fichasRed E D ⟨pos,lam,mu,b,a⟩) ↔ J b ∧
       perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩) := Iff.rfl
  rw [hiff]
  by_cases hb : J b <;>
    by_cases hp : perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩) <;>
    simp only [hb,hp,true_and,false_and,if_true,if_false,mul_zero,zero_mul,
      Paralelas.factor,mul_assoc,A,B]

theorem evalua (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (a : Puerto) :
    parLeido E D v pos lam mu a =
      entrada T D pos lam mu a (Abiertas.campoLeido E (clave v a) a) :=
  ReinasTerna.Puerto.pesos E (clave v a) a (D.entrada T pos lam mu a)
    (D.lineaP T pos lam mu a) (D.lineaP T pos lam mu (D.par a)) (D.tipo a)
    a.esNudo (D.par a).esNudo

def H (Y : DatosRama n s J p b B K r U L R C w) (x y : Linea) : ℂ :=
  if x ∈ soporte n L ∧ y ∈ soporte n L then
    Cuadrado.H n (catalogo n U) L (viva L Y.x) x y else 0

def nucleo (Y : DatosRama n s J p b B K r U L R C w) (v a : Puerto) (x y : Linea) : ℂ :=
  if a = v then H Y x y else dTorres (soporte n R) (soporte n C) s x y

def producto (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) (lam : Fin D.m → ℤ) :=
  let T := (Balance.motor Y).T
  ∏ a ∈ D.primeros, entrada T D (fun _ => u) lam 0 a (nucleo Y v a)

theorem radio (Y : DatosRama n s J p b B K r U L R C w)
    (h : Forma D) (hv : v ∈ enlaces D) (u : Fin n × Fin n) (lam : Fin D.m → ℤ) :
    let T := (Balance.motor Y).T
    (∏ a ∈ D.primeros, entrada T D (fun _ => u) lam 0 a (campoFisico Y (clave v a) a)) =
      ((2*r:ℝ):ℂ) * producto Y D v u lam := by
  intro T
  obtain ⟨hp,ht,ho⟩ := mem_filter.mp hv
  have hn := sinMarca h hp
  have hm : v ∈ D.primeros := mem_filter.mpr ⟨hp,ho⟩
  have hi : entrada T D (fun _ => u) lam 0 v (campoFisico Y (clave v v) v) =
      ((2*r:ℝ):ℂ) * entrada T D (fun _ => u) lam 0 v (nucleo Y v v) := by
    have he (x y) : campoFisico Y (clave v v) v x y =
        ((2*r:ℝ):ℂ) * nucleo Y v v x y := by
      simp [campoFisico,nucleo,clave,H,hn,mul_ite]
    cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
      simp only [entrada,ReinasTerna.Puerto.orienta,ht,ha,hb,he] <;> ring
  have hh (a) (ha : a ∈ D.primeros.erase v) :
      campoFisico Y (clave v a) a = nucleo Y v a := by
    funext x y
    simp [campoFisico,nucleo,clave,(mem_erase.mp ha).1]
  dsimp only [producto]
  rw [← mul_prod_erase _ _ hm,hi,mul_assoc]
  refine congrArg (fun z : ℂ => ((2*r:ℝ):ℂ)*z) ?_
  conv_rhs => rw [← mul_prod_erase _ _ hm]
  exact congrArg (_ * ·) (prod_congr rfl fun a ha => by rw [hh a ha])

theorem unicaPosicion (E : Etiquetas X) (h : Forma D) (v : Puerto) :
    lectura E D v = ∑ u : Fin T.n × Fin T.n, termino E D v (fun _ => u) := by
  have hq := h.uno
  let i : Fin D.q := ⟨0,by omega⟩
  rw [desarma]
  symm
  refine sum_bij (fun u _ _ => u) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro u _ u' _ e
    exact congrFun e i
  · intro pos _
    refine ⟨pos i,mem_univ _,funext fun j => congrArg pos (Fin.ext ?_)⟩
    have := i.isLt
    have := j.isLt
    omega

theorem enLineas (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) (h : Forma D) (hv : v ∈ permitidos D) :
    let M := Balance.motor Y
    lectura M.etiquetas D v = ((2*r:ℝ):ℂ)^2 *
      ∑ u : Fin n × Fin n, Paralelas.factor M.T D * (sitio Y u *
        ∑ lam ∈ lineas M.T D, producto Y D v u lam) := by
  intro M
  rw [unicaPosicion _ h,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold termino lineas
  rw [mul_sum _ _ (sitio Y u),mul_sum,mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  have he (i : Fin D.q) :
      sitioLeido M.etiquetas (D.dirs i) u.1 u.2 = sitioFisico Y u :=
    ReinasTerna.Puerto.sitioRama Y hN _ u
  have hs : sitioFisico Y u = ((2*r:ℝ):ℂ)*sitio Y u := by
    simp [sitioFisico,ReinasRetorno.Marca.sitio,mul_ite]
  rw [show D.lineasMarca M.T = {0} by simp [Diagrama.lineasMarca,h.vacio],sum_singleton,
    prod_congr rfl (fun i _ => he i),prod_const,card_univ,Fintype.card_fin,
    show sitioFisico Y u ^ D.q = sitioFisico Y u by rw [h.uno,pow_one],hs]
  have campo (a : Puerto) : Abiertas.campoLeido M.etiquetas (clave v a) a =
      campoFisico Y (clave v a) a := ReinasTerna.Puerto.campoRama Y hN _ _
  simp only [evalua,campo]
  rw [radio Y h (mem_filter.mp hv).1 u lam]
  ring

def lista (T : Tablero) := (sumasFinitas 1 T).1.choose.filter fun d => d.q = 1

theorem formaLista (h : D ∈ lista T) : Forma D := by
  obtain ⟨hd,hq⟩ := mem_filter.mp h
  obtain ⟨hv,_,hm,hj⟩ := ((sumasFinitas 1 T).1.choose_spec.1 D).mp hd
  exact ⟨hv,hm,hq,by simpa using hj⟩

def enBruto (Y : DatosRama n s J p b B K r U L R C w) :=
  let T := (Balance.motor Y).T
  ∑ d ∈ lista T, ∑ v ∈ permitidos d, ∑ u : Fin n × Fin n,
    Paralelas.factor T d * (sitio Y u * ∑ lam ∈ lineas T d, producto Y d v u lam)

theorem sinPaquetes (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) :
    ReinasTerna.Vuelta.ordinarios (Balance.motor Y).etiquetas 1 =
      ((2*r:ℝ):ℂ)^2 * enBruto Y := by
  dsimp only [enBruto]
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hf := formaLista hd
  rw [separa _ hf,mul_sum]
  exact sum_congr rfl fun v hv => enLineas Y hN hf hv

section Formas

def libre (D : Diagrama) (k : ℕ) : Prop :=
  ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧
    D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo k t

def anclas (D : Diagrama) := (range D.m).filter fun k => ¬ libre D k

def apoyos (D : Diagrama) := (anclas D).image fun k => Puerto.sitio 0 (D.fam k)

theorem cuentaLibres (D : Diagrama) : D.f = ((range D.m).filter (libre D)).card := by
  unfold Diagrama.f
  apply congrArg Finset.card
  ext k
  simp only [mem_filter,libre]

theorem sumaAnclas (D : Diagrama) : D.f + (anclas D).card = D.m := by
  rw [cuentaLibres,anclas,filter_card_add_filter_neg_card_eq_card,card_range]

theorem sinIdentidadInterna (h : Forma D) {i : ℕ} {F : Fam}
    (hp : Puerto.sitio i F ∈ D.Puertos) (ht : D.tipo (.sitio i F) = .identidad) :
    Puerto.sitio i F ∈ apoyos D := by
  have hq := h.uno
  obtain ⟨hi,hF⟩ := (sitio_mem D i F).mp hp
  obtain ⟨ha,_,hn,_⟩ := v_par h.valida hp
  have hf := (v_ident h.valida hp ht).1
  have hm := sinMarca h ha
  cases he : D.par (.sitio i F) with
  | marca => contradiction
  | sitio j G =>
    rw [he] at ha hf
    have hj := ((sitio_mem D j G).mp ha).1
    have hg : G = F := hf
    exact (hn (by rw [he,hg,show j = i by omega])).elim
  | nudo k t =>
    rw [he] at ha hf
    have hk := ((nudo_mem D k t).mp ha).1
    have hg : D.fam k = F := hf
    have han : k ∈ anclas D := mem_filter.mpr ⟨mem_range.mpr hk,
      fun hno => hno ⟨i,F,t,hi,hF,ht,he⟩⟩
    exact mem_image.mpr ⟨k,han,by rw [hg,show i = 0 by omega]⟩

theorem techo (h : Forma D) : D.Puertos.card ≤ 4 + 2*D.m := by
  let I := apoyos D
  let F := D.Puertos.filter fun a => D.tipo a = .campo
  have hs : D.Puertos ⊆ F ∪ (I ∪ I.image D.par) := by
    intro a ha
    cases ht : D.tipo a with
    | campo => exact mem_union_left _ (mem_filter.mpr ⟨ha,ht⟩)
    | identidad =>
      apply mem_union_right
      have hn := sinMarca h ha
      cases a with
      | marca => contradiction
      | sitio i G => exact mem_union_left _ (sinIdentidadInterna h ha ht)
      | nudo k t =>
        obtain ⟨hb,hi,_,ht'⟩ := v_par h.valida ha
        have hno := (v_ident h.valida ha ht).2
        have hn' := sinMarca h hb
        cases he : D.par (.nudo k t) with
        | marca => contradiction
        | nudo j u => simp [he,Puerto.esNudo] at hno
        | sitio i G =>
          rw [he] at hi ht' hb
          exact mem_union_right _ (mem_image.mpr
            ⟨_,sinIdentidadInterna h hb (ht'.trans ht),hi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have hf : F.card ≤ 2*D.k := fn_campo h.valida
  have hu := card_union_le I (I.image D.par)
  have hi := card_image_le (s:=I) (f:=D.par)
  have hc : I.card ≤ (anclas D).card := card_image_le
  have := cantidad h
  have := sumaAnclas D
  omega

theorem suelo (h : Forma D) (l : ℕ) (hl : ∀ k < D.m, l ≤ D.puertos k) :
    (D.dirs 0).card + D.m*l ≤ D.Puertos.card := by
  let S := (D.dirs 0).image (Puerto.sitio 0)
  let W := (range D.m ×ˢ range l).image fun x => Puerto.nudo x.1 x.2
  have hS : S.card = (D.dirs 0).card :=
    card_image_of_injective _ (fun _ _ e => (Puerto.sitio.inj e).2)
  have hW : W.card = D.m*l := by
    have hi : Function.Injective (fun x : ℕ × ℕ => Puerto.nudo x.1 x.2) :=
      fun _ _ e => Prod.ext (Puerto.nudo.inj e).1 (Puerto.nudo.inj e).2
    unfold W
    rw [card_image_of_injective _ hi,card_product,card_range,card_range]
  have hd : Disjoint S W := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨G,_,rfl⟩ := mem_image.mp ha
    simp [W] at hb
  have hs : S ∪ W ⊆ D.Puertos := by
    refine union_subset ?_ ?_
    · intro a ha
      obtain ⟨G,hG,rfl⟩ := mem_image.mp ha
      exact (sitio_mem D 0 G).mpr ⟨by rw [h.uno]; decide,hG⟩
    intro a ha
    obtain ⟨⟨k,t⟩,hkt,rfl⟩ := mem_image.mp ha
    obtain ⟨hk,ht⟩ := mem_product.mp hkt
    have hk' := mem_range.mp hk
    exact (nudo_mem D k t).mpr ⟨hk',lt_of_lt_of_le (mem_range.mp ht) (hl k hk')⟩
  rw [← hS,← hW,← card_union_of_disjoint hd]
  exact card_le_card hs

theorem campos (h : Forma D) : 2 * D.k ≤ D.Puertos.card := by
  let I := enlaces D
  have hd : Disjoint I (I.image D.par) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    obtain ⟨hp,_,ho⟩ := mem_filter.mp hb'
    have hl := (mem_filter.mp ha).2.2
    rw [(v_par h.valida hp).2.1] at hl
    omega
  have hu : I ∪ I.image D.par ⊆ D.Puertos := by
    refine union_subset (filter_subset _ _) ?_
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact (v_par h.valida (mem_filter.mp hb).1).1
  have hi : Set.InjOn D.par (↑I : Set Puerto) := by
    intro a ha b hb he
    exact (v_par h.valida (mem_filter.mp ha).1).2.1.symm.trans
      ((congrArg D.par he).trans (v_par h.valida (mem_filter.mp hb).1).2.1)
  have he := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_iff.mpr hi,← two_mul] at he
  exact he

/-- Los puertos de identidad del sitio determinan nudos distintos. En
coste uno sólo quedan un sitio cuártico o un sitio y un nudo cúbicos. -/
theorem formas (h : Forma D) :
    (D.m = 0 ∧ D.f = 0 ∧ (D.dirs 0).card = 4) ∨
    (D.m = 1 ∧ D.f ≤ 1 ∧ (D.dirs 0).card = 3 ∧ D.puertos 0 = 3) := by
  have hq := h.uno
  have hc := v_card h.valida (i:=0) (by omega)
  have ht := techo h
  have hs := suelo h 3 (fun _ hk => v_puertos h.valida hk)
  have hf := sumaAnclas D
  by_cases hm : D.m = 0
  · have hsub : D.Puertos ⊆ (D.dirs 0).image (Puerto.sitio 0) := by
      intro a ha
      have hn := sinMarca h ha
      cases a with
      | marca => contradiction
      | nudo k t => have := ((nudo_mem D k t).mp ha).1; omega
      | sitio i F =>
        obtain ⟨hi,hF⟩ := (sitio_mem D i F).mp ha
        rw [show i = 0 by omega] at hF ⊢
        exact mem_image_of_mem _ hF
    have := (card_le_card hsub).trans card_image_le
    have := campos h
    have := cantidad h
    omega
  have hm' : D.m = 1 := by omega
  have hu := suelo h (D.puertos 0) (fun k hk => by rw [show k = 0 by omega])
  rw [hm',one_mul] at hu
  have h₃ := v_puertos h.valida (κ:=0) (by omega)
  omega

theorem factor (h : Forma D) (T : Tablero) :
    Paralelas.factor T D = if D.m = 0 then 1 else 1/3 := by
  have hc (k : Fin D.m) : D.puertos k = 3 := by
    have := k.isLt
    rcases formas h with ⟨hm,_⟩|⟨hm,_,_,hp⟩
    · omega
    · rw [show k.val = 0 by omega,hp]
  rw [Paralelas.factor,prod_congr rfl (fun k _ => congrArg pesoNudo (hc k)),prod_const,
    card_univ,Fintype.card_fin]
  rcases formas h with ⟨hm,_⟩|⟨hm,_⟩ <;>
    norm_num [h.uno,hm,pesoNudo,Nat.factorial,Diagrama.pesoMarca,h.vacio]

end Formas

section Libre

variable {a b' : Puerto}

theorem distintos (h : Forma D) (ha : a ∈ D.primeros) (hb : b' ∈ D.primeros)
    (hn : a ≠ b') :
    a ≠ D.par b' ∧ D.par a ≠ b' ∧ D.par a ≠ D.par b' := by
  obtain ⟨hp,ho⟩ := mem_filter.mp ha
  obtain ⟨hq,hu⟩ := mem_filter.mp hb
  have hi := (v_par h.valida hp).2.1
  have hj := (v_par h.valida hq).2.1
  refine ⟨?_,?_,fun e => hn (hi.symm.trans ((congrArg D.par e).trans hj))⟩
  · intro e
    rw [e,hj] at ho
    omega
  · intro e
    rw [e] at hi ho
    rw [hi] at hu
    omega

theorem menor (h : Forma D) (ha : a ∈ D.Puertos) :
    ∃ b ∈ D.primeros, b = a ∨ D.par b = a := by
  obtain ⟨hp,hi,hn,_⟩ := v_par h.valida ha
  by_cases ho : a.orden < (D.par a).orden
  · exact ⟨a,mem_filter.mpr ⟨ha,ho⟩,Or.inl rfl⟩
  have he : a.orden ≠ (D.par a).orden := fun e => hn (orden_inj e).symm
  exact ⟨D.par a,mem_filter.mpr ⟨hp,by rw [hi]; omega⟩,Or.inr hi⟩

def restante (D : Diagrama) (v : Puerto) :=
  (D.dirs 0).filter fun F => Puerto.sitio 0 F ≠ v ∧ Puerto.sitio 0 F ≠ D.par v

structure Suelto (D : Diagrama) (v : Puerto) : Prop extends Forma D where
  libre : D.f ≠ 0
  abre : v ∈ permitidos D

theorem cuenta (h : Suelto D v) :
    D.m = 1 ∧ D.f = 1 ∧ (D.dirs 0).card = 3 ∧ D.puertos 0 = 3 ∧ D.k = 3 := by
  have := formas h.toForma
  have := cantidad h.toForma
  have := h.libre
  omega

theorem fijados (h : Suelto D v) (k t : ℕ) (ha : Puerto.nudo k t ∈ D.Puertos) :
    D.tipo (.nudo k t) = .campo ∧ Puerto.nudo k t ≠ v ∧ D.par (.nudo k t) ≠ v := by
  have he := (mem_filter.mp h.abre).2
  have hr : intactos D v = range D.m :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range,he,(cuenta h).1,(cuenta h).2.1])
  obtain ⟨hk,ht⟩ := (nudo_mem D k t).mp ha
  have hm : k ∈ intactos D v := by rw [hr]; exact mem_range.mpr hk
  exact (mem_filter.mp hm).2 t ht

theorem todos (h : Suelto D v) : D.primeros = enlaces D := by
  have hz : apoyos D = ∅ := by
    have := sumaAnclas D
    obtain ⟨hm,hf,_⟩ := cuenta h
    rw [apoyos,card_eq_zero.mp (show (anclas D).card = 0 by omega),image_empty]
  ext a
  constructor
  · intro ha
    obtain ⟨hp,ho⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hp,?_,ho⟩
    have hn := sinMarca h.toForma hp
    cases a with
    | marca => contradiction
    | nudo k t => exact (fijados h k t hp).1
    | sitio i F =>
      cases ht : D.tipo (.sitio i F) with
      | campo => rfl
      | identidad =>
        have := sinIdentidadInterna h.toForma hp ht
        rw [hz] at this
        contradiction
  intro ha
  obtain ⟨hp,_,ho⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hp,ho⟩

theorem dosSitios (h : Suelto D v) :
    ∃ F ∈ D.dirs 0, ∃ G ∈ D.dirs 0, F ≠ G ∧
      v = .sitio 0 F ∧ D.par v = .sitio 0 G := by
  have hp := (mem_filter.mp (mem_filter.mp h.abre).1).1
  obtain ⟨hb,hi,hn,_⟩ := v_par h.valida hp
  have sitioDe (a) (ha : a ∈ D.Puertos) (he : a = v ∨ D.par a = v) :
      ∃ F ∈ D.dirs 0, a = .sitio 0 F := by
    have hh := sinMarca h.toForma ha
    cases a with
    | marca => contradiction
    | nudo k t =>
      obtain ⟨_,h₁,h₂⟩ := fijados h k t ha
      exact (he.elim h₁ h₂).elim
    | sitio i F =>
      obtain ⟨h₁,h₂⟩ := (sitio_mem D i F).mp ha
      have := h.uno
      have hi' : i = 0 := by omega
      subst i
      exact ⟨F,h₂,rfl⟩
  obtain ⟨F,hF,he⟩ := sitioDe _ hp (Or.inl rfl)
  obtain ⟨G,hG,he'⟩ := sitioDe _ hb (Or.inr hi)
  exact ⟨F,hF,G,hG,fun e => hn (by rw [he',he,e]),he,he'⟩

theorem otroSitio (h : Suelto D v) :
    ∃ F, restante D v = {F} := by
  obtain ⟨F,hF,G,hG,hne,he,he'⟩ := dosSitios h
  have heq : restante D v = ((D.dirs 0).erase F).erase G := by
    ext H
    simp only [restante,he']
    simp [he,and_assoc,and_left_comm,and_comm]
  rw [heq]
  apply card_eq_one.mp
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hG⟩),card_erase_of_mem hF,(cuenta h).2.2.1]

/-- Un nudo libre obliga al segundo sitio a unir dos puertos del
primero. Las dos aristas restantes son una mixta y una vuelta. -/
theorem patron (h : Suelto D v) {F : Fam} (hf : restante D v = {F}) :
    ∃ a ∈ D.primeros.erase v, ∃ b, (D.primeros.erase v).erase a = {b} ∧
      (∃ t, (a = .sitio 0 F ∧ D.par a = .nudo 0 t) ∨
        (D.par a = .sitio 0 F ∧ a = .nudo 0 t)) ∧
      ∃ t u, b = .nudo 0 t ∧ D.par b = .nudo 0 u := by
  have hv : v ∈ D.primeros := by rw [todos h]; exact (mem_filter.mp h.abre).1
  have hmem : F ∈ restante D v := by rw [hf]; simp
  obtain ⟨hF,h₁,h₂⟩ := mem_filter.mp hmem
  have hq := h.uno
  have hm := (cuenta h).1
  have hp := (sitio_mem D 0 F).mpr ⟨by omega,hF⟩
  obtain ⟨a,ha,he⟩ := menor h.toForma hp
  have hn : a ≠ v := by
    rintro rfl
    exact he.elim (fun e => h₁ e.symm) (fun e => h₂ e.symm)
  have ha' := mem_erase.mpr ⟨hn,ha⟩
  have hc : ((D.primeros.erase v).erase a).card = 1 := by
    rw [card_erase_of_mem ha',card_erase_of_mem hv,todos h,show (enlaces D).card = D.k from rfl,
      (cuenta h).2.2.2.2]
  obtain ⟨b,hb⟩ := card_eq_one.mp hc
  have otro (x) (hx : x ∈ D.Puertos) (hx₁ : x ≠ v) (hx₂ : x ≠ D.par v)
      (hx₃ : x ≠ Puerto.sitio 0 F) : ∃ t, x = Puerto.nudo 0 t := by
    have hh := sinMarca h.toForma hx
    cases x with
    | marca => contradiction
    | sitio i G =>
      obtain ⟨hi,hG⟩ := (sitio_mem D i G).mp hx
      have hi' : i = 0 := by omega
      subst i
      have hh' : G ∈ restante D v := mem_filter.mpr ⟨hG,hx₁,hx₂⟩
      rw [hf,mem_singleton] at hh'
      exact (hx₃ (by rw [hh'])).elim
    | nudo k t =>
      have := ((nudo_mem D k t).mp hx).1
      exact ⟨t,by rw [show k = 0 by omega]⟩
  refine ⟨a,ha',b,hb,?_,?_⟩
  · obtain ⟨h₃,h₄,h₅⟩ := distintos h.toForma ha hv hn
    have hpa := (mem_filter.mp ha).1
    obtain ⟨hpa',_,hne,_⟩ := v_par h.valida hpa
    rcases he with he|he
    · obtain ⟨t,ht⟩ := otro _ hpa' h₄ h₅ (by rw [← he]; exact hne)
      exact ⟨t,Or.inl ⟨he,ht⟩⟩
    · obtain ⟨t,ht⟩ := otro _ hpa hn h₃ (by rw [← he]; exact hne.symm)
      exact ⟨t,Or.inr ⟨he,ht⟩⟩
  have hb' : b ∈ (D.primeros.erase v).erase a := by rw [hb]; simp
  obtain ⟨hb₁,hb'⟩ := mem_erase.mp hb'
  obtain ⟨hb₂,hb'⟩ := mem_erase.mp hb'
  obtain ⟨hu,hu',hu''⟩ := distintos h.toForma hb' hv hb₂
  obtain ⟨hw,hw',hw''⟩ := distintos h.toForma hb' ha hb₁
  have hpb := (mem_filter.mp hb').1
  obtain ⟨t,ht⟩ := otro _ hpb hb₂ hu (by
    rcases he with e|e
    · rw [← e]; exact hb₁
    · rw [← e]; exact hw)
  obtain ⟨u,hu⟩ := otro _ (v_par h.valida hpb).1 hu' hu'' (by
    rcases he with e|e
    · rw [← e]; exact hw'
    · rw [← e]; exact hw'')
  exact ⟨t,u,ht,hu⟩

end Libre

section Sumas
open ReinasRetorno.Marca (masaEje)

def diagonal (s : ℝ) : ℂ := ((3/(4*s):ℝ):ℂ)

theorem fila (A E : Finset Linea) (hd : Disjoint A E) (t : ℝ) (x y : Linea) :
    (-(dTorres A E t x y : ℂ)) * (dTorres A E t y y : ℂ) =
      -(dTorres A E t y x : ℂ) * diagonal t := by
  rw [simetriaTorres hd t x y]
  by_cases ha : y ∈ A
  · simp [dTorres,ha,filaT,diagonal]
  by_cases he : y ∈ E
  · simp [dTorres,ha,he,filaT,diagonal]
  simp [dTorres,ha,he]

def lado (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama) (v : Puerto)
    (u : Fin n × Fin n) :=
  let T := (Balance.motor Y).T
  let x := D.lineaP T (fun _ => u) (fun _ => 0) 0
  H Y (x v) (x (D.par v))

theorem libreProducto (Y : DatosRama n s J p b B K r U L R C w)
    (h : Suelto D v) {F : Fam} (hf : restante D v = {F}) (u : Fin n × Fin n) (l : ℤ) :
    let T := (Balance.motor Y).T
    producto Y D v u (fun _ => l) =
      lado Y D v u * (-(dTorres (soporte n R) (soporte n C) s (D.fam 0,l) (T.linea F u) : ℂ) *
        diagonal s) := by
  intro T
  let A := soporte n R
  let E := soporte n C
  let y : Linea := (D.fam 0,l)
  let x := T.linea F u
  let f := fun a => entrada T D (fun _ => u) (fun _ => l) 0 a (nucleo Y v a)
  obtain ⟨a,ha,b,hb,⟨t,h₁⟩,w',z,hb',he⟩ := patron h hf
  have hv : v ∈ D.primeros := by rw [todos h]; exact (mem_filter.mp h.abre).1
  have hb'' : b ∈ (D.primeros.erase v).erase a := by rw [hb]; simp
  have hv' := (mem_filter.mp (mem_filter.mp h.abre).1).2.1
  have ha' := mem_of_mem_erase ha
  have hc : D.tipo a = .campo := (mem_filter.mp ((todos h) ▸ ha' : a ∈ enlaces D)).2.1
  have hb₀ := mem_of_mem_erase (mem_of_mem_erase hb'')
  have hk : D.tipo b = .campo := (mem_filter.mp ((todos h) ▸ hb₀ : b ∈ enlaces D)).2.1
  have hq : 0 < D.q := by rw [h.uno]; decide
  have hm : 0 < D.m := by rw [(cuenta h).1]; decide
  have ha₀ := (mem_erase.mp ha).1
  have hb₁ := (mem_erase.mp (mem_of_mem_erase hb'')).1
  have hV : f v = lado Y D v u := by
    obtain ⟨G,_,J',_,_,hG,hJ⟩ := dosSitios h
    change f v = H Y (D.lineaP T (fun _ => u) (fun _ => 0) 0 v)
      (D.lineaP T (fun _ => u) (fun _ => 0) 0 (D.par v))
    simp only [f,entrada,hv',hJ]
    simp only [hG,ReinasTerna.Puerto.orienta,Puerto.esNudo,Diagrama.lineaP,
      dif_pos hq,nucleo,if_true]
  have otro (c : Puerto) (hn : c ≠ v) :
      nucleo Y v c = fun x y => (dTorres A E s x y : ℂ) := by
    funext x y
    simp only [nucleo,if_neg hn,A,E]
  have hA : f a = -(dTorres A E s x y : ℂ) := by
    rcases h₁ with ⟨h₂,h₃⟩|⟨h₃,h₂⟩ <;>
      simp only [f,entrada,hc,h₃,otro a ha₀] <;>
      simp only [h₂,ReinasTerna.Puerto.orienta,Puerto.esNudo,Diagrama.lineaP,
        dif_pos hm,dif_pos hq,neg_one_mul,A,E,x,y]
  have hB : f b = (dTorres A E s y y : ℂ) := by
    simp only [f,entrada,hk,he,otro b hb₁]
    simp only [hb',ReinasTerna.Puerto.orienta,Puerto.esNudo,Diagrama.lineaP,
      dif_pos hm,A,E,y]
  change (∏ a ∈ D.primeros, f a) = _
  rw [← mul_prod_erase _ _ hv,← mul_prod_erase _ _ ha,hb,prod_singleton,
    hV,hA,hB,fila A E (separadas n Y.H.separa)]

def libreSuma (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) :=
  let T := (Balance.motor Y).T
  ∑ F ∈ restante D v, lado Y D v u *
    (-masaEje (T.lineas (D.fam 0)) (D.fam 0) (soporte n R) (soporte n C) s (T.linea F u) *
      diagonal s)

theorem contrae (Y : DatosRama n s J p b B K r U L R C w)
    (h : Suelto D v) (u : Fin n × Fin n) :
    (∑ lam ∈ lineas (Balance.motor Y).T D, producto Y D v u lam) = libreSuma Y D v u := by
  obtain ⟨F,hf⟩ := otroSitio h
  dsimp only [libreSuma]
  rw [ReinasRetorno.Marca.sumaNudo (cuenta h).1,hf,sum_singleton,
    sum_congr rfl (fun l _ => libreProducto Y h hf u l),← mul_sum,← sum_mul,sum_neg_distrib,
    ReinasRetorno.Marca.sumaEje]

def fijaSuma (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) :=
  let T := (Balance.motor Y).T
  let lam := indices (T:=T) D u
  if lam ∈ lineas T D then producto Y D v u lam else 0

theorem anclada (Y : DatosRama n s J p b B K r U L R C w)
    (h : Forma D) (hf : D.f = 0) (v : Puerto) (u : Fin n × Fin n) :
    (∑ lam ∈ lineas (Balance.motor Y).T D, producto Y D v u lam) = fijaSuma Y D v u := by
  let T := (Balance.motor Y).T
  let l := indices (T:=T) D u
  have he (lam) (hn : lam ≠ l) : producto Y D v u lam = 0 :=
    ReinasRetorno.Marca.fija h.valida hf (T:=T) u lam hn 0 (nucleo Y v)
  dsimp only [fijaSuma]
  by_cases hl : l ∈ lineas T D
  · rw [if_pos hl,sum_eq_single_of_mem l hl (fun lam _ hn => he lam hn)]
  rw [if_neg hl]
  exact sum_eq_zero fun lam h => he lam (fun e => hl (e ▸ h))

def valor (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) :=
  if D.f = 0 then fijaSuma Y D v u else libreSuma Y D v u

def precio (Y : DatosRama n s J p b B K r U L R C w) :=
  let T := (Balance.motor Y).T
  (s:ℂ) * ∑ d ∈ lista T, ∑ v ∈ permitidos d, ∑ u : Fin n × Fin n,
    (if d.m = 0 then (1:ℂ) else 1/3) * (sitio Y u * valor Y d v u)

/-- La suma ya no contiene paquetes de Taylor, posiciones múltiples,
líneas de marca ni líneas de nudo. Se preservan los puertos numerados. -/
theorem fisica (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 0 < ordenInsercion J n) :
    (s:ℂ) * ReinasTerna.Vuelta.ordinarios (Balance.motor Y).etiquetas 1 =
      ((2*r:ℝ):ℂ)^2 * precio Y := by
  rw [sinPaquetes Y hN,mul_left_comm]
  dsimp only [precio,enBruto]
  refine congrArg (fun z : ℂ => ((2*r:ℝ):ℂ)^2 * ((s:ℂ) * z)) ?_
  refine sum_congr rfl fun d hd => sum_congr rfl fun v hv => sum_congr rfl fun u _ => ?_
  have h := formaLista hd
  rw [factor h,valor]
  by_cases hf : d.f = 0
  · rw [if_pos hf,anclada Y h hf]
  · rw [if_neg hf,contrae Y ⟨h,hf,hv⟩]

end Sumas

section Multiplicidad

theorem sinLibres (h : Forma D) (hf : D.f = 0) :
    permitidos D = enlaces D := by
  have hc (v : Puerto) : intactos D v ⊆ (range D.m).filter (libre D) := by
    intro k hk
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hk,?_⟩
    rintro ⟨i,F,t,hi,hF,he,hp⟩
    have hs := (sitio_mem D i F).mpr ⟨hi,hF⟩
    obtain ⟨ha,_,_,hx⟩ := v_par h.valida hs
    rw [hp] at ha hx
    have := (ht t ((nudo_mem D k t).mp ha).2).1
    simp [he,this] at hx
  refine filter_true_of_mem fun v _ => le_antisymm ?_ ?_
  · rw [cuentaLibres]
    exact card_le_card (hc v)
  rw [hf]
  exact Nat.zero_le _

theorem dosElecciones (h : Forma D) (hf : D.f = 0) :
    (permitidos D).card = 2 := by
  rw [sinLibres h hf,show (enlaces D).card = D.k from rfl,cantidad h,hf]

theorem unaEleccion (h : Suelto D v) : permitidos D = {v} := by
  obtain ⟨F,hf⟩ := otroSitio h
  obtain ⟨a,ha,b,hb,⟨t,ht⟩,r,z,hb',_⟩ := patron h hf
  ext c
  rw [mem_singleton]
  refine ⟨?_,fun e => e.symm ▸ h.abre⟩
  intro hc
  obtain ⟨G,_,J',_,_,hG,hJ⟩ := dosSitios (D:=D) (v:=c) ⟨h.toForma,h.libre,hc⟩
  by_contra hcv
  have hc' : c ∈ D.primeros := by rw [todos h]; exact (mem_filter.mp hc).1
  by_cases hca : c = a
  · rw [hca] at hG hJ
    rcases ht with ⟨_,e⟩|⟨_,e⟩
    · rw [hJ] at e
      contradiction
    rw [hG] at e
    contradiction
  have he : c ∈ (D.primeros.erase v).erase a :=
    mem_erase.mpr ⟨hca,mem_erase.mpr ⟨hcv,hc'⟩⟩
  rw [hb,mem_singleton] at he
  rw [he,hb'] at hG
  contradiction

end Multiplicidad

section Atomos
open ReinasRetorno.Marca (masas masaEje)

def indicador (n : ℕ) (e : Finset ℕ) (x y : Linea) : ℂ :=
  if x ∈ soporte n e ∧ y ∈ soporte n e ∧ x ≠ y then 1 else 0

theorem margen (Y : DatosRama n s J p b B K r U L R C w) (x y : Linea) :
    H Y x y = ∑ e ∈ fibrasFila (catalogo n U) L, indicador n e x y * masas Y e := by
  by_cases hh : x = y
  · subst y
    have hg (a) : columnasGram (columna n) (viva L Y.x) x x a = fun _ => 0 := by
      funext z
      simp [columnasGram]
    have hz : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
    simp [H,Cuadrado.H,hg,hz,indicador]
  unfold H
  split
  · rename_i h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h.1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h.2
    rw [Cuadrado.entrada n k j (Margenes.derivada Y hk)]
    refine sum_congr rfl fun e _ => ?_
    by_cases h₁ : k ∈ e <;> by_cases h₂ : j ∈ e <;>
      simp [indicador,ReinasMetas.Exterior.pertenece,h₁,h₂,hh,masas]
  rename_i h
  symm
  refine sum_eq_zero fun e he => ?_
  have hs : soporte n e ⊆ soporte n L := ReinasMetas.Exterior.restringe n (mem_filter.mp he).2
  have hn : ¬(x ∈ soporte n e ∧ y ∈ soporte n e ∧ x ≠ y) :=
    fun h' => h ⟨hs h'.1,hs h'.2.1⟩
  rw [indicador,if_neg hn,zero_mul]

def d (n s : ℕ) (R C : Finset ℕ) (x y : Linea) : ℂ :=
  dTorres (soporte n R) (soporte n C) s x y

def baseFija (s : ℕ) (L R C : Finset ℕ) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) (e : Finset ℕ) :=
  let T := tablero n s L
  let l := indices (T:=T) D u
  if l ∈ lineas T D then entrada T D (fun _ => u) l 0 v (indicador n e) *
    ∏ a ∈ D.primeros.erase v, entrada T D (fun _ => u) l 0 a (d n s R C)
  else 0

def baseLibre (s : ℕ) (L R C : Finset ℕ) (D : Diagrama)
    (v : Puerto) (u : Fin n × Fin n) (e : Finset ℕ) :=
  let T := tablero n s L
  let x := D.lineaP T (fun _ => u) (fun _ => 0) 0
  indicador n e (x v) (x (D.par v)) * ∑ F ∈ restante D v,
    -masaEje (T.lineas (D.fam 0)) (D.fam 0) (soporte n R) (soporte n C) s (T.linea F u) *
      diagonal s

theorem campoMargen (Y : DatosRama n s J p b B K r U L R C w)
    (hv : v ∈ enlaces D) (u : Fin n × Fin n) (l : Fin D.m → ℤ) :
    let T := tablero n s L
    entrada T D (fun _ => u) l 0 v (nucleo Y v v) =
      ∑ e ∈ fibrasFila (catalogo n U) L,
        entrada T D (fun _ => u) l 0 v (indicador n e) * masas Y e := by
  intro T
  have ht := (mem_filter.mp hv).2.1
  cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
    simp only [entrada,ReinasTerna.Puerto.orienta,ht,ha,hb,nucleo,if_true,margen,
      mul_assoc,mul_sum]

/-- En una entrada con núcleo explícito no interviene el campo de
mayoración del tablero. Una identidad sólo compara etiquetas de línea. -/
theorem entradaBase (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) (l : Fin D.m → ℤ) (a : Puerto) (f : Linea → Linea → ℂ) :
    entrada (Balance.motor Y).T D (fun _ => u) l 0 a f =
      entrada (tablero n s L) D (fun _ => u) l 0 a f := by
  have he (p : Puerto) : D.lineaP (Balance.motor Y).T (fun _ => u) l 0 p =
      D.lineaP (tablero n s L) (fun _ => u) l 0 p := by
    cases p <;> rfl
  cases ht : D.tipo a <;> cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
    simp only [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,ht,ha,hb,he]

theorem fijaMargen (Y : DatosRama n s J p b B K r U L R C w)
    (hv : v ∈ enlaces D) (u : Fin n × Fin n) :
    fijaSuma Y D v u = ∑ e ∈ fibrasFila (catalogo n U) L, baseFija s L R C D v u e * masas Y e := by
  let T := tablero n s L
  let l := indices (T:=T) D u
  have hm : v ∈ D.primeros := mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.2⟩
  have he (a) (ha : a ∈ D.primeros.erase v) : nucleo Y v a = d n s R C := by
    funext x y
    simp [nucleo,(mem_erase.mp ha).1,d]
  have ht : (∏ a ∈ D.primeros, entrada (Balance.motor Y).T D (fun _ => u) l 0 a (nucleo Y v a)) =
      ∏ a ∈ D.primeros, entrada T D (fun _ => u) l 0 a (nucleo Y v a) :=
    prod_congr rfl fun a _ => entradaBase Y D u l a _
  change (if l ∈ lineas T D then
    (∏ a ∈ D.primeros, entrada (Balance.motor Y).T D (fun _ => u) l 0 a (nucleo Y v a))
    else 0) = _
  rw [ht]
  by_cases hl : l ∈ lineas T D
  · have hp : (∏ a ∈ D.primeros.erase v, entrada T D (fun _ => u) l 0 a (nucleo Y v a)) =
        ∏ a ∈ D.primeros.erase v, entrada T D (fun _ => u) l 0 a (d n s R C) :=
      prod_congr rfl (fun a ha => by rw [he a ha])
    rw [if_pos hl,← mul_prod_erase _ _ hm, campoMargen Y hv u l,hp,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    dsimp only [baseFija]
    rw [if_pos hl]
    exact mul_right_comm _ _ _
  rw [if_neg hl]
  symm
  refine sum_eq_zero fun e _ => ?_
  dsimp only [baseFija]
  rw [if_neg hl,zero_mul]

theorem libreMargen (Y : DatosRama n s J p b B K r U L R C w)
    (D : Diagrama) (v : Puerto) (u : Fin n × Fin n) :
    libreSuma Y D v u = ∑ e ∈ fibrasFila (catalogo n U) L, baseLibre s L R C D v u e * masas Y e := by
  dsimp only [libreSuma,lado]
  rw [← mul_sum,margen,sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Atomos

section Incidencias
open ReinasRetorno.Marca (masas)

def estructura (s : ℕ) (L R C : Finset ℕ) (D : Diagrama) (v : Puerto)
    (u : Fin n × Fin n) (e : Finset ℕ) : ℂ :=
  (if D.m = 0 then (1:ℂ) else 1/3) *
    if D.f = 0 then baseFija s L R C D v u e else baseLibre s L R C D v u e

theorem aporte (Y : DatosRama n s J p b B K r U L R C w)
    (hv : v ∈ permitidos D) (u : Fin n × Fin n) :
    (if D.m = 0 then (1:ℂ) else 1/3) * (sitio Y u * valor Y D v u) =
      ∑ e ∈ fibrasFila (catalogo n U) L, estructura s L R C D v u e * (sitio Y u * masas Y e) := by
  by_cases hf : D.f = 0 <;>
    simp only [valor,estructura,hf,if_true,if_false,fijaMargen Y (mem_filter.mp hv).1,
      libreMargen,mul_sum] <;>
    refine sum_congr rfl fun e _ => ?_ <;> ring

theorem agrupa {α : Type} (A : Finset Diagrama) (E : Finset α)
    (f : Diagrama → Puerto → α → ℂ) :
    (∑ D ∈ A, ∑ v ∈ permitidos D, ∑ e ∈ E, f D v e) =
      ∑ e ∈ E, ∑ D ∈ A, ∑ v ∈ permitidos D, f D v e := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem listaUnica (T T' : Tablero) : lista T = lista T' := by
  ext d
  simp only [lista,mem_filter,(sumasFinitas 1 T).1.choose_spec.1,
    (sumasFinitas 1 T').1.choose_spec.1]

/-- Núcleo de incidencias independiente de la curva, el radio y los pesos. -/
def coeficiente (s : ℕ) (L R C : Finset ℕ) (u : Fin n × Fin n) (e : Finset ℕ) :=
  (s:ℂ) * ∑ D ∈ lista (tablero n s L), ∑ v ∈ permitidos D, estructura s L R C D v u e

/-- En el sector de un sitio el primer átomo es una casilla.
El segundo recorre la fibra entera. -/
theorem porPares (Y : DatosRama n s J p b B K r U L R C w) :
    precio Y = ∑ u : Fin n × Fin n, ∑ e ∈ fibrasFila (catalogo n U) L,
      coeficiente s L R C u e * (sitio Y u * masas Y e) := by
  dsimp only [precio]
  rw [agrupa,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (D : Diagrama) (_ : D ∈ lista (Balance.motor Y).T) :=
    sum_congr (rfl : permitidos D = permitidos D) (fun _ hv => aporte Y hv u)
  rw [sum_congr rfl he,agrupa,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold coeficiente
  rw [mul_assoc,sum_mul]
  exact congrArg ((s:ℂ) * ·) (sum_congr (listaUnica _ _) fun _ _ => (sum_mul _ _ _).symm)

end Incidencias

section Interseccion
open ReinasRetorno.Marca (masas)

theorem comun {a : Finset ℕ} {x y : Linea} (e : Finset ℕ)
    (hx : x ∈ soporte n a) (hy : y ∈ soporte n a) :
    indicador n e x y = indicador n (a ∩ e) x y := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp [indicador,ReinasMetas.Exterior.pertenece,hk,hj]

theorem escaso {e : Finset ℕ} (h : e.card ≤ 1) (n : ℕ) (x y : Linea) :
    indicador n e x y = 0 := by
  have hc : (soporte n e).card ≤ 1 := card_image_le.trans h
  refine if_neg fun hh => hh.2.2 (card_le_one.mp hc _ hh.1 _ hh.2.1)

theorem enCasilla (s : ℕ) (L : Finset ℕ) (u : Fin n × Fin n) (F : Fam) :
    (tablero n s L).linea F u ∈ soporte n (cuatro u.1 u.2) := by
  rw [nombresCasilla]
  cases F <;> simp [Tablero.linea,idx]

theorem fijadoEnCasilla (s : ℕ) (L : Finset ℕ) (h : Forma D)
    (u : Fin n × Fin n) {a : Puerto} (ha : a ∈ D.Puertos) :
    let T := tablero n s L
    D.lineaP T (fun _ => u) (indices (T:=T) D u) 0 a ∈ soporte n (cuatro u.1 u.2) := by
  intro T
  have hn := sinMarca h ha
  cases a with
  | marca => contradiction
  | sitio i F =>
    simp only [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    exact enCasilla s L u F
  | nudo k t =>
    simp only [Diagrama.lineaP,dif_pos ((nudo_mem _ _ _).mp ha).1]
    exact enCasilla s L u (D.fam k)

theorem recortaFija (s : ℕ) (L R C : Finset ℕ) (h : Forma D)
    (hv : v ∈ enlaces D) (u : Fin n × Fin n) (e : Finset ℕ) :
    baseFija s L R C D v u e = baseFija s L R C D v u (cuatro u.1 u.2 ∩ e) := by
  let T := tablero n s L
  let l := indices (T:=T) D u
  obtain ⟨hp,ht,_⟩ := mem_filter.mp hv
  have hx := fijadoEnCasilla s L h u hp
  have hy := fijadoEnCasilla s L h u (v_par h.valida hp).1
  have he : entrada T D (fun _ => u) l 0 v (indicador n e) =
      entrada T D (fun _ => u) l 0 v (indicador n (cuatro u.1 u.2 ∩ e)) := by
    cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
      simp only [entrada,ReinasTerna.Puerto.orienta,ht,ha,hb,T,l,comun e hx hy,comun e hy hx]
  dsimp only [baseFija]
  rw [he]

theorem recortaLibre (s : ℕ) (L R C : Finset ℕ) (h : Suelto D v)
    (u : Fin n × Fin n) (e : Finset ℕ) :
    baseLibre s L R C D v u e = baseLibre s L R C D v u (cuatro u.1 u.2 ∩ e) := by
  obtain ⟨F,_,G,_,_,hF,hG⟩ := dosSitios h
  let x := D.lineaP (tablero n s L) (fun _ => u) (fun _ => 0) 0
  have hq : 0 < D.q := by rw [h.uno]; decide
  have hs (J : Fam) : x (.sitio 0 J) ∈ soporte n (cuatro u.1 u.2) := by
    simp only [x,Diagrama.lineaP,dif_pos hq]
    exact enCasilla s L u J
  have hx : x v ∈ soporte n (cuatro u.1 u.2) := by rw [hF]; exact hs F
  have hy : x (D.par v) ∈ soporte n (cuatro u.1 u.2) := by rw [hG]; exact hs G
  dsimp only [baseLibre]
  rw [comun e hx hy]

theorem recorta (s : ℕ) (L R C : Finset ℕ) (u : Fin n × Fin n) (e : Finset ℕ) :
    coeficiente s L R C u e = coeficiente s L R C u (cuatro u.1 u.2 ∩ e) := by
  unfold coeficiente
  refine congrArg ((s:ℂ) * ·) (sum_congr rfl fun D hD => sum_congr rfl fun v hv => ?_)
  have h := formaLista hD
  unfold estructura
  by_cases hf : D.f = 0
  · rw [if_pos hf,if_pos hf,recortaFija s L R C h (mem_filter.mp hv).1 u e]
  rw [if_neg hf,if_neg hf,recortaLibre s L R C ⟨h,hf,hv⟩ u e]

theorem nulo (s : ℕ) (L R C : Finset ℕ) (u : Fin n × Fin n)
    {e : Finset ℕ} (he : e.card ≤ 1) :
    coeficiente s L R C u e = 0 := by
  unfold coeficiente
  refine Eq.trans ?_ (mul_zero (s:ℂ))
  refine congrArg ((s:ℂ) * ·) (sum_eq_zero fun D _ => sum_eq_zero fun v hv => ?_)
  have ht := (mem_filter.mp (mem_filter.mp hv).1).2.1
  cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
    simp [estructura,baseFija,baseLibre,entrada,ReinasTerna.Puerto.orienta,ht,ha,hb,escaso he]

end Interseccion

section Contacto
open ReinasRetorno.Marca (masas)

/-- El primer argumento fija la casilla. El último registra las líneas comunes. -/
def contacto (n s : ℕ) (L R C a M : Finset ℕ) : ℂ :=
  ∑ u : Fin n × Fin n, if a = cuatro u.1 u.2 then coeficiente s L R C u M else 0

theorem contactoNulo (n s : ℕ) (L R C a : Finset ℕ) {M : Finset ℕ} (h : M.card ≤ 1) :
    contacto n s L R C a M = 0 := by
  refine sum_eq_zero fun u _ => ?_
  rw [nulo s L R C u h,ite_self]

theorem contactoCasilla (n s : ℕ) (L R C a M : Finset ℕ) (h : a.card ≠ 4) :
    contacto n s L R C a M = 0 := by
  refine sum_eq_zero fun u _ => if_neg ?_
  intro he
  exact h (by rw [he,cardCuatro])

/-- Contracción sobre la misma fibra que la de la marca. Sólo contribuyen
una casilla como primer átomo y una intersección de al menos dos líneas. -/
theorem porInterseccion (Y : DatosRama n s J p b B K r U L R C w) :
    let I := fibrasFila (catalogo n U) L
    let w := masas Y
    precio Y = ∑ a ∈ I, ∑ e ∈ I, contacto n s L R C a (a ∩ e) * w a * w e := by
  intro I w
  let f (u : Fin n × Fin n) (a e : Finset ℕ) :=
    (if a = cuatro u.1 u.2 then coeficiente s L R C u (a ∩ e) else 0) * w a * w e
  have paso (u : Fin n × Fin n) (e : Finset ℕ) :
      coeficiente s L R C u e * (sitio Y u * masas Y e) = ∑ a ∈ I, f u a e := by
    rw [recorta s L R C u e]
    by_cases hu : cuatro u.1 u.2 ∈ I
    · rw [sum_eq_single_of_mem _ hu]
      · unfold ReinasRetorno.Marca.sitio
        rw [if_pos hu]
        simp only [f,if_true,mul_assoc,w,masas]
      exact fun a _ ha => by simp [f,ha]
    have hz : sitio Y u = 0 := if_neg hu
    rw [hz,zero_mul,mul_zero]
    symm
    refine sum_eq_zero fun a ha => ?_
    have he : a ≠ cuatro u.1 u.2 := fun h => hu (h ▸ ha)
    simp [f,he]
  rw [porPares]
  calc
    _ = ∑ u : Fin n × Fin n, ∑ a ∈ I, ∑ e ∈ I, f u a e := by
      refine sum_congr rfl fun u _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun e _ => paso u e
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp only [contacto,sum_mul,f]

end Contacto

end Trabajo
end
end ReinasFisica.UnSitio
