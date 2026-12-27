import ReinasNexos.Paralelas

/-! El sector con dos paralelas se extrae de la suma literal de la red.
La condición en cada puerto se aplica antes del producto y de la suma
sobre las líneas. -/
namespace ReinasNexos.Abiertas
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia
open ReinasEmpareja ReinasComponentes
open Paralelas hiding catalogo
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 2500

section Familias
variable {D : Diagrama} {T : Tablero} {X : Campos T} {F G : Fam} {v : Puerto}

def pasa (v p : Puerto) (c : Cadena) : Prop :=
  if p = v then longitud c = 0 else longitud c = 1 ∧ c.sitios.sum = 0 ∧ tramos c = ∅

def perfil (v : Puerto) (A : Ficha D) : Prop :=
  ∀ p ∈ enlaces D, pasa v p (A.cadena p)

def visible (A : Ficha D) : Prop :=
  (gradoSitios A,gradoAuxiliar A) = (2,1) ∧ Cadenas.Paralelas A

theorem nAristas (hf : Forma F G D) : (enlaces D).card = 3 := by
  obtain ⟨σ,rfl⟩ := recupera hf
  exact tres F G σ

theorem otrosDos (hf : Forma F G D) (hv : v ∈ enlaces D) :
    ∃ p r, p ≠ r ∧ (enlaces D).erase v = {p,r} := by
  apply card_eq_two.mp
  rw [card_erase_of_mem hv,nAristas hf]

theorem cruza (hf : Forma F G D) {p : Puerto} (hp : p ∈ enlaces D) : Cadenas.Cruza D p := by
  obtain ⟨σ,rfl⟩ := recupera hf
  rcases dosLados F G σ (mem_filter.mp hp).1 with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨0,1,i,σ i,rfl,izq F G σ i,by decide,by change 0 < (2:ℕ); decide,
      by change 1 < (2:ℕ); decide⟩
  · exact ⟨1,0,i,σ.symm i,rfl,der F G σ i,by decide,by change 1 < (2:ℕ); decide,
      by change 0 < (2:ℕ); decide⟩

theorem dePerfil (hf : Forma F G D) (A : Ficha D) (hv : v ∈ enlaces D)
    (h : perfil v A) : visible A := by
  have hz : longitud (A.cadena v) = 0 := by simpa [pasa] using h v hv
  have hz' : (A.cadena v).sitios.sum = 0 := by rw [List.length_eq_zero_iff.mp hz,List.sum_nil]
  have hr (p) (hp : p ∈ (enlaces D).erase v) : longitud (A.cadena p) = 1 ∧
      (A.cadena p).sitios.sum = 0 ∧ tramos (A.cadena p) = ∅ := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    simpa [pasa,hne] using h p hm
  have he : paresElementales A = 1 := by
    have ht (p) (hp : p ∈ (enlaces D).erase v) : (tramos (A.cadena p)).card = 0 := by
      rw [(hr p hp).2.2,card_empty]
    unfold paresElementales
    rw [← add_sum_erase _ _ hv,sum_eq_zero ht]
    simp [tramos,hz]
  have hm : marcaIdentidad A = ∅ := by simp [marcaIdentidad,marca_mem,hf.vacio]
  have hg : gradoAuxiliar A = 1 := by
    have hp := pagoLibres A hf.valida
    rw [hm,card_empty] at hp
    unfold gradoAuxiliar
    rw [hm,card_empty]
    omega
  have ha : gradoSitios A = 2 := by
    have hq : (∑ i, (A.orden i + 1)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hi := i.isLt
      have := hf.sinSitios
      omega
    have ht (p) (hp : p ∈ (enlaces D).erase v) :
        longitud (A.cadena p) + (A.cadena p).sitios.sum = 1 := by
      rw [(hr p hp).1,(hr p hp).2.1]
    unfold gradoSitios
    rw [hq,← add_sum_erase _ _ hv,sum_congr rfl ht,sum_const,smul_eq_mul,mul_one,
        card_erase_of_mem hv,nAristas hf,hz,hz']
    norm_num
  obtain ⟨p,r,hne,he'⟩ := otrosDos hf hv
  have hp : p ∈ (enlaces D).erase v := by rw [he']; simp
  have hr' : r ∈ (enlaces D).erase v := by rw [he']; simp
  refine ⟨by rw [ha,hg],hf.vacio,hf.dos,nAristas hf,hf.tres,fun _ => cruza hf,
    p,mem_of_mem_erase hp,r,mem_of_mem_erase hr',hne.symm,(hr p hp).1,(hr r hr').1,
    (hr p hp).2.2,(hr r hr').2.2,?_⟩
  intro t ht hn hn'
  by_cases htv : t = v
  · exact htv.symm ▸ hz
  have htm : t ∈ (enlaces D).erase v := mem_erase.mpr ⟨htv,ht⟩
  simp [he',hn,hn'] at htm

theorem deVisible (hf : Forma F G D) (A : Ficha D) (h : visible A) :
    ∃! v, v ∈ enlaces D ∧ perfil v A := by
  obtain ⟨v,⟨hv,hz,ht⟩,_⟩ := distingue A hf.valida hf.sinSitios h.2
  have hv' := (pertenece.mp hv).2
  have ha : gradoSitios A = 2 := congrArg Prod.fst h.1
  have hlen : (∑ p ∈ enlaces D, longitud (A.cadena p)) = 2 := by
    have he (p) (hp : p ∈ (enlaces D).erase v) : longitud (A.cadena p) = 1 :=
      (ht p (mem_of_mem_erase hp) (mem_erase.mp hp).1).1
    rw [← add_sum_erase _ _ hv',sum_congr rfl he,sum_const,smul_eq_mul,mul_one,
      card_erase_of_mem hv',nAristas hf,hz]
  simp only [gradoSitios,sum_add_distrib] at ha
  have hs : (∑ p ∈ enlaces D, (A.cadena p).sitios.sum) = 0 := by omega
  refine ⟨v,⟨hv',?_⟩,?_⟩
  · intro p hp
    unfold pasa
    split
    · rename_i e
      exact e.symm ▸ hz
    · rename_i hn
      exact ⟨(ht p hp hn).1,(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs p hp,
        (ht p hp hn).2⟩
  · rintro u ⟨hu,hu'⟩
    by_contra hn
    have := (ht u hu hn).1
    have he : longitud (A.cadena u) = 0 := by simpa [pasa] using hu' u hu
    omega

def sector (E : Etiquetas X) (D : Diagrama) : ℂ :=
  ∑ i ∈ (redAbierta X D).claves with
      grados (fichasRed E) D i = (2,1) ∧ Cadenas.Paralelas (fichasRed E D i),
    (redAbierta X D).peso i

def pieza (E : Etiquetas X) (D : Diagrama) (v : Puerto) : ℂ :=
  ∑ i ∈ (redAbierta X D).claves with perfil v (fichasRed E D i), (redAbierta X D).peso i

theorem separa (E : Etiquetas X) (hf : Forma F G D) :
    sector E D = ∑ v ∈ enlaces D, pieza E D v := by
  unfold sector pieza
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let A := fichasRed E D i
  by_cases hv : grados (fichasRed E) D i = (2,1) ∧ Cadenas.Paralelas (fichasRed E D i)
  · obtain ⟨v,⟨hm,hp⟩,hu⟩ := deVisible hf A hv
    rw [if_pos hv,sum_eq_single_of_mem v hm,if_pos hp]
    intro p hm' hn
    exact if_neg (fun h => hn (hu p ⟨hm',h⟩))
  · rw [if_neg hv]
    exact (sum_eq_zero fun p hp => if_neg (fun h => hv (dePerfil hf A hp h))).symm

variable (F G)

def diagramas (T : Tablero) :=
  (sumasFinitas 1 T).1.choose.filter (fun d => d.q = 0 ∧ d.fam 0 = F ∧ d.fam 1 = G)

theorem enSuma (hf : Forma F G D) : D ∈ diagramas F G T := by
  obtain ⟨σ,rfl⟩ := recupera hf
  exact mem_filter.mpr ⟨((sumasFinitas 1 T).1.choose_spec.1 _).mpr
    ⟨valido F G σ,conexo F G σ,rfl,coste F G σ⟩,rfl,rfl,rfl⟩

theorem restringe (E : Etiquetas X) :
    (∑ d ∈ diagramas F G T, sector E d) = ∑ a ∈ Paralelas.catalogo F G, pieza E a.1 a.2 := by
  symm
  rw [← sum_fiberwise_of_maps_to (s:=Paralelas.catalogo F G) (g:=Prod.fst) (t:=diagramas F G T)
      (fun a ha => enSuma F G (pertenece.mp ha).1)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hq,hf,hg⟩ := mem_filter.mp hd
  have hv := (((sumasFinitas 1 T).1.choose_spec.1 d).mp hd).1
  by_cases h : Forma F G d
  · rw [separa E h]
    symm
    refine sum_bij (fun v _ => (d,v)) ?_ ?_ ?_ ?_
    · exact fun v hm => mem_filter.mpr ⟨pertenece.mpr ⟨h,hm⟩,rfl⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
    · rintro ⟨u,v⟩ hu
      obtain ⟨hm,hu⟩ := mem_filter.mp hu
      change u = d at hu
      subst u
      exact ⟨v,(pertenece.mp hm).2,rfl⟩
    · exact fun _ _ => rfl
  have he : ((Paralelas.catalogo F G).filter (fun a => a.1 = d)) = ∅ := by
    refine eq_empty_of_forall_not_mem ?_
    rintro ⟨u,v⟩ hu
    obtain ⟨hm,hu⟩ := mem_filter.mp hu
    change u = d at hu
    subst u
    exact h (pertenece.mp hm).1
  rw [he,sum_empty]
  symm
  unfold sector
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨_,_,hp⟩ := mem_filter.mp hi
  obtain ⟨v,⟨hm,_⟩,_⟩ := distingue _ hv hq hp
  rw [hf,hg] at hm
  exact (h (pertenece.mp hm).1).elim

section Productos
variable {F G}

theorem filtroProducto {ι : Type} [Fintype ι] (P : ι → Paquete)
    (Q : ∀ i, (P i).indice → Prop) (H : (prodPaq P).indice → Prop)
    (he : ∀ a, H a ↔ ∀ i, Q i (a i)) :
    (∑ a ∈ (prodPaq P).claves with H a, (prodPaq P).peso a) =
      ∏ i, ∑ b ∈ (P i).claves with Q i b, (P i).peso b := by
  rw [prod_univ_sum (fun i => (P i).claves.filter (Q i)) (fun i b => (P i).peso b)]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter,prodPaq,Fintype.mem_piFinset,he]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem todos (hf : Forma F G D) : enlaces D = D.primeros := by
  ext p
  constructor
  · intro h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  · intro h
    obtain ⟨hp,ho⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,campo hf hp,ho⟩

def lee (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) : ℂ :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    pasa v p (leePuerto E D pos lam mu p a), (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hf : Forma F G D) (b : ∀ i : Fin D.q,
    (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ enlaces D, lee E D v pos lam mu p := by
  rw [todos hf,← prod_attach D.primeros (lee E D v pos lam mu),← univ_eq_attach]
  refine filtroProducto (fun p : D.primeros => parAbierto X D pos lam mu p)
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

theorem sinSitios {ι : Type} [Fintype ι] [IsEmpty ι] (P : ι → Paquete) (z : ℂ) :
    (∑ b ∈ (prodPaq P).claves, (prodPaq P).peso b * z) = z := by
  rw [← sum_mul]
  change (∑ b ∈ Fintype.piFinset (fun i => (P i).claves), ∏ i, (P i).peso (b i)) * z = z
  rw [← prod_univ_sum (fun i => (P i).claves) (fun i b => (P i).peso b)]
  simp

end Productos

section Desarma

variable {F G}

theorem desarma (E : Etiquetas X) (hf : Forma F G D) (v : Puerto) :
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
      rw [← mul_sum,sinSitios]

def campoLeido (E : Etiquetas X) (v p : Puerto) (x y : Linea) :=
  ∑ a ∈ (X.campo x y).claves with pasa v p (E.campo x y a), (X.campo x y).peso a

theorem campoKK (E : Etiquetas X) (v p : Puerto) (e : ℝ) (x y : Linea)
    (t : Tipo) (a b : Bool) (ht : t = .campo) (ha : a = true) (hb : b = true) :
    (∑ i ∈ (paqueteParZ (X:=X) e x y t a b).claves with
        pasa v p (codigoParZ E e x y t a b i),
      (paqueteParZ (X:=X) e x y t a b).peso i) = campoLeido E v p x y := by
  subst t a b
  rfl

theorem orienta (E : Etiquetas X) (v : Puerto) (σ : Perm)
    (pos : Fin (triple F G σ).q → Fin T.n × Fin T.n)
    (lam : Fin 2 → ℤ) {p : Puerto} (hp : p ∈ enlaces (triple F G σ)) :
    lee E (triple F G σ) v pos lam 0 p =
      leePar (campoLeido E v p) p (F,lam 0) (G,lam 1) := by
  let D := triple F G σ
  have he : p.esNudo = true ∧ (D.par p).esNudo = true := by
    obtain ⟨k,l,t,u,he,hf,_⟩ := cruza (forma F G σ) hp
    unfold D
    rw [hf,he]
    exact ⟨rfl,rfl⟩
  have h : lee E D v pos lam 0 p =
      campoLeido E v p (D.lineaP T pos lam 0 p) (D.lineaP T pos lam 0 (D.par p)) :=
    campoKK E v p (D.entrada T pos lam 0 p) (D.lineaP T pos lam 0 p)
      (D.lineaP T pos lam 0 (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
      (mem_filter.mp hp).2.1 he.1 he.2
  refine h.trans ?_
  unfold D
  rcases dosLados F G σ (mem_filter.mp hp).1 with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [izq]
    rfl
  · rw [der]
    rfl

theorem dosLineas (T : Tablero) (σ : Perm) (f : Linea → Linea → ℂ) :
    (∑ lam ∈ Fintype.piFinset
        (fun k : Fin 2 => T.lineas ((triple F G σ).fam k)),
      f (F,lam 0) (G,lam 1)) =
      ∑ a ∈ T.lineas F, ∑ b ∈ T.lineas G, f (F,a) (G,b) := by
  rw [← sum_product (T.lineas F) (T.lineas G) (fun ab => f (F,ab.1) (G,ab.2))]
  refine sum_bij (fun lam _ => (lam 0,lam 1)) ?_ ?_ ?_ ?_
  · intro lam hm
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hm 0,Fintype.mem_piFinset.mp hm 1⟩
  · intro l _ l' _ e
    funext k
    fin_cases k
    · exact (Prod.mk.inj e).1
    · exact (Prod.mk.inj e).2
  · rintro ⟨a,b⟩ hm
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    refine ⟨![a,b],Fintype.mem_piFinset.mpr ?_,rfl⟩
    intro k
    fin_cases k
    · exact ha
    · exact hb
  · exact fun _ _ => rfl

theorem enLineas (E : Etiquetas X) (hf : Forma F G D) (v : Puerto) :
    pieza E D v =
      ∑ a ∈ T.lineas F, ∑ b ∈ T.lineas G,
        factor T D * ∏ p ∈ enlaces D, leePar (campoLeido E v p) p (F,a) (G,b) := by
  rw [desarma E hf v]
  obtain ⟨σ,rfl⟩ := recupera hf
  letI : IsEmpty (Fin (triple F G σ).q) := ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
  rw [Fintype.sum_unique,← dosLineas (F:=F) (G:=G) T σ
    (fun x y => factor T (triple F G σ) * ∏ p ∈ enlaces (triple F G σ),
       leePar (campoLeido E v p) p x y)]
  refine sum_congr rfl fun lam _ => congrArg (factor T (triple F G σ) * ·) ?_
  exact prod_congr rfl fun p hp => orienta E v σ default lam hp

end Desarma
end Familias

section Fisica

open ReinasRecorte ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina ReinasRamas

theorem localiza {ι : Type} (S A B : Finset Linea) (s ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ) (v p : Puerto) (x y : Linea) :
    let P := arista S (eTorres A B s) (pTorres A B s) (hPaq ρ N I Y) N x y
    let J := leeArista S (eTorres A B s) (tramosTorres A B s) (Cadenas.indiceH ρ N I Y) N x y
    (∑ i ∈ P.claves with pasa v p (J i), P.peso i) =
      (if p = v then Paralelas.base S A B s ρ N I Y else Cadenas.pura S A B s ρ N I Y 1) x y := by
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

variable (F G : Fam) {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

/-- Peso de todas las claves del sector de dos enlaces paralelos de
longitud uno. Se conservan las coincidencias de familias y de líneas. -/
theorem fisica (Y : DatosRama n s J p b B K r D L R C w)
    (h : 0 < ordenInsercion J n) :
    let M := Balance.motor Y
    let H := Cuadrado.H n (catalogo n D) L (viva L Y.x)
    (∑ d ∈ diagramas F G M.T, sector M.etiquetas d) =
      ∑ a ∈ M.T.lineas F, ∑ c ∈ M.T.lineas G,
        (dTorres (soporte n R) (soporte n C) s (F,a) (G,c) : ℂ) *
          ((2*r:ℝ):ℂ)^2 * H (F,a) (G,c) ^ 2 := by
  intro M H
  let S := soporte n L
  let A := soporte n R
  let B := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n D) L
  let W := columnasGram (columna n) (viva L Y.x)
  have e (v p : Puerto) :
      campoLeido M.etiquetas v p =
      (if p = v then Paralelas.base S A B s (2*r) N I W
       else Cadenas.pura S A B s (2*r) N I W 1) :=
    funext fun x => funext fun y => localiza S A B s (2*r) N I W v p x y
  have ep (a : Diagrama × Puerto) (ha : a ∈ Paralelas.catalogo F G) :
      pieza M.etiquetas a.1 a.2 =
      ∑ u ∈ M.T.lineas F, ∑ w ∈ M.T.lineas G, factor M.T a.1 *
       ∏ p ∈ enlaces a.1, aristaFija S A B s (2*r) N I W a.2 p (F,u) (G,w) := by
    rw [enLineas M.etiquetas (Paralelas.pertenece.mp ha).1]
    simp only [e,aristaFija]
  rw [restringe F G M.etiquetas,sum_congr rfl ep,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  have ha' : (F,a) ∈ S := (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (F,a)).mp ha
  have hc' : (G,c) ∈ S := (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (G,c)).mp hc
  exact Paralelas.contrae (F:=F) (G:=G) S A B s (2*r) N I W M.T h
    (separadas n Y.H.separa) ha' hc'
    (Cuadrado.simetria n (catalogo n D) L (viva L Y.x) (F,a) (G,c))

end Fisica

end
end ReinasNexos.Abiertas
