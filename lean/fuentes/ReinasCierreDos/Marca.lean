import ReinasUnion

/-! El primer grado de inserción en las redes marcadas sin sitios.
La inversión de una cadena intercambia los dos tramos visibles. Construimos
la ficha ya orientada para mantener literalmente su grado auxiliar. -/
namespace ReinasCierreDos.Marca
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia
open ReinasRecorte hiding orienta
open ReinasEmpareja ReinasComponentes ReinasNexos ReinasInserta ReinasDiscos
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFisica ReinasFibras.Insercion
open ReinasTerna.Puerto (primero orienta entrada)
open ReinasRetorno.Marca (marcada primeroMem ajeno independiente sumaExtremo sumaMarca)
open ReinasUnion
open ReinasUnion.Vacio (modelo recta regular campoLeido asigna)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 2700
variable {D : Diagrama} {T : Tablero} {X : Campos T} {v a : Puerto}
variable {n s J p : ℕ} {L R C U : Finset ℕ} {b B K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

section Fichas

def gira (a b : Bool) (c : Cadena) : Cadena :=
  if a = true ∧ b = false then invierte c else c

theorem giraCero (a b : Bool) : gira a b elemental = elemental := by
  unfold gira
  split <;> rfl

theorem sitios (a b : Bool) (c : Cadena) :
    longitud (gira a b c) = longitud c ∧ (gira a b c).sitios.sum = c.sitios.sum := by
  unfold gira
  split <;> simp [longitud,invierte]

theorem distingue (a b : Bool) {t u : Bool × Bool}
    (h : gira a b (modelo t.1 t.2) = gira a b (modelo u.1 u.2)) : t = u := by
  have h₀ := congrArg (fun c => c.usaCampo 0) h
  have h₁ := congrArg (fun c => c.usaCampo 1) h
  unfold gira at h₀ h₁
  split_ifs at h₀ h₁ <;>
    simp [modelo,ReinasCorrespondencia.prolonga,invierte,longitud] at h₀ h₁ <;>
    exact Prod.ext (by assumption) (by assumption)

theorem revierte {c : Cadena} (h : recta c) (v p : Puerto) (t : Bool × Bool) :
    invierte c = invierte ((Vacio.clave D v t).cadena p) ↔
      c = (Vacio.clave D v t).cadena p := by
  refine ⟨fun he => ?_,congrArg invierte⟩
  have h₀ := congrArg longitud he
  have h₁ := congrArg (fun d => d.sitios.sum) he
  rw [(invierteExtremos c).1,(invierteExtremos _).1] at h₀
  by_cases hp : p = v
  · rw [show (Vacio.clave D v t).cadena p = modelo t.1 t.2 by simp [Vacio.clave,hp]]
      at h₀ h₁ he ⊢
    obtain ⟨u,hu⟩ := h.2 h₀ (by
      simpa [invierte,modelo,ReinasCorrespondencia.prolonga] using h₁)
    rw [hu] at he ⊢
    rw [distingue true false (t:=u) (u:=t) he]
  rw [show (Vacio.clave D v t).cadena p = elemental by simp [Vacio.clave,hp]] at h₀ ⊢
  exact h.1 h₀

def firma (D : Diagrama) (v : Puerto) (t : Bool × Bool) : Ficha D :=
  ⟨fun _ => 0, fun p => gira p.esNudo (D.par p).esNudo ((Vacio.clave D v t).cadena p)⟩

theorem unica {z z' : Puerto × Bool × Bool}
    (h : firma D z.1 z.2 = firma D z'.1 z'.2) : z = z' := by
  obtain ⟨v,t⟩ := z
  obtain ⟨u,y⟩ := z'
  have he := congrArg (fun f => f.cadena v) h
  by_cases hv : v = u
  · subst u
    simp only [firma,Vacio.clave,if_true] at he
    exact Prod.ext rfl (distingue _ _ he)
  have := congrArg longitud he
  simp only [firma,Vacio.clave,hv,if_true,if_false,(sitios _ _ _).1] at this
  exact (Nat.one_ne_zero this).elim

theorem parRegular {E : Etiquetas X} (he : regular E) (e : ℝ) (x y : Linea)
    (t : Tipo) (a b : Bool) (i) :
    ∃ c, recta c ∧ (t = .identidad → c = elemental) ∧
      codigoParZ E e x y t a b i = gira a b c := by
  cases t <;> cases a <;> cases b
  all_goals first
    | exact ⟨elemental,⟨fun _ => rfl,fun hx => by cases hx⟩,fun _ => rfl,rfl⟩
    | exact ⟨_,he x y i,by simp,rfl⟩
    | exact ⟨_,he y x i,by simp,rfl⟩

theorem regularidad {E : Etiquetas X} (he : regular E)
    (i : (redAbierta X D).indice) (a : Puerto) :
    ∃ c, recta c ∧ (a ∉ enlaces D → c = elemental) ∧
      (fichasRed E D i).cadena a = gira a.esNudo (D.par a).esNudo c := by
  obtain ⟨pos,lam,mu,b,u⟩ := i
  change ∃ c, recta c ∧ (a ∉ enlaces D → c = elemental) ∧
    (if h : a ∈ D.primeros then leePuerto E D pos lam mu a (u ⟨a,h⟩)
     else elemental) = gira a.esNudo (D.par a).esNudo c
  split
  next h =>
    obtain ⟨c,hc,hi,hh⟩ := parRegular he (D.entrada T pos lam mu a) (D.lineaP T pos lam mu a)
      (D.lineaP T pos lam mu (D.par a)) (D.tipo a) a.esNudo (D.par a).esNudo (u ⟨a,h⟩)
    refine ⟨c,hc,fun hn => hi ?_,hh⟩
    cases ht : D.tipo a with
    | identidad => rfl
    | campo => exact (hn (mem_filter.mpr ⟨(mem_filter.mp h).1,ht,(mem_filter.mp h).2⟩)).elim
  exact ⟨elemental,⟨fun _ => rfl,fun hx => by cases hx⟩,fun _ => rfl,(giraCero _ _).symm⟩

theorem clasifica {E : Etiquetas X} (he : regular E) (hq : D.q = 0)
    (i : (redAbierta X D).indice) (ha : gradoSitios (fichasRed E D i) = 1) :
    ∃ z : Puerto × Bool × Bool, z.1 ∈ enlaces D ∧ fichasRed E D i = firma D z.1 z.2 := by
  let A := fichasRed E D i
  obtain ⟨v,hv,hl,_⟩ := ReinasEmpareja.Vacio.cadenaUno A hq ha
  let f := fun a => longitud (A.cadena a) + (A.cadena a).sitios.sum
  have hh : (∑ a ∈ enlaces D, f a) ≤ 1 := (Nat.le_add_left _ _).trans ha.le
  rw [← add_sum_erase _ _ hv] at hh
  obtain ⟨c,hc,_,hv'⟩ := regularidad he i v
  have hz : (A.cadena v).sitios.sum = 0 := by unfold f at hh; omega
  rw [show A.cadena v = _ from hv',(sitios _ _ _).1] at hl
  rw [show A.cadena v = _ from hv',(sitios _ _ _).2] at hz
  obtain ⟨t,hc'⟩ := hc.2 hl hz
  refine ⟨(v,t),hv,congrArg₂ (Ficha.mk (D:=D)) ?_ ?_⟩
  · funext j
    exact (Nat.not_lt_zero j.val (hq ▸ j.isLt)).elim
  funext a
  by_cases hn : a = v
  · subst a
    simpa [firma,Vacio.clave,hc'] using hv'
  obtain ⟨d,hd,hne,ha'⟩ := regularidad he i a
  have h₀ : d = elemental := by
    by_cases hm : a ∈ enlaces D
    · have hs := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hn,hm⟩)
      have hl' : longitud (A.cadena v) = 1 := by rw [show A.cadena v = _ from hv',(sitios _ _ _).1,hl]
      have hz' : longitud (A.cadena a) = 0 := by unfold f at hh hs; omega
      rw [show A.cadena a = _ from ha',(sitios _ _ _).1] at hz'
      exact hd.1 hz'
    exact hne hm
  simpa [firma,Vacio.clave,hn,h₀] using ha'

def pieza (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool) :=
  ∑ i ∈ (redAbierta X D).claves with fichasRed E D i = firma D v t, (redAbierta X D).peso i

/-- Sólo se cambia el índice de la suma. Ambos grados se leen de la ficha
completa y se conservan aunque la identidad quede fuera de los enlaces. -/
theorem separa {E : Etiquetas X} (he : regular E) (hq : D.q = 0) (g : ℕ) :
    porGrados (redAbierta X D) (grados (fichasRed E) D) 1 g =
      ∑ z ∈ (enlaces D ×ˢ (univ : Finset (Bool × Bool))) with
        (gradoSitios (firma D z.1 z.2),gradoAuxiliar (firma D z.1 z.2)) = (1,g),
        pieza E D z.1 z.2 := by
  let Z := (enlaces D ×ˢ (univ : Finset (Bool × Bool))).filter fun z =>
    (gradoSitios (firma D z.1 z.2),gradoAuxiliar (firma D z.1 z.2)) = (1,g)
  unfold porGrados pieza
  change _ = ∑ z ∈ Z, ∑ i ∈ (redAbierta X D).claves with
    fichasRed E D i = firma D z.1 z.2, (redAbierta X D).peso i
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : grados (fichasRed E) D i = (1,g)
  · obtain ⟨z,hm,hz⟩ := clasifica he hq i (congrArg Prod.fst h)
    have hZ : z ∈ Z := mem_filter.mpr ⟨mem_product.mpr ⟨hm,mem_univ _⟩,by rw [← hz]; exact h⟩
    rw [if_pos h,sum_eq_single_of_mem z hZ,if_pos hz]
    exact fun q _ hn => if_neg fun hq' => hn (unica (hq'.symm.trans hz))
  rw [if_neg h]
  symm
  refine sum_eq_zero fun z hz => if_neg fun hh => h ?_
  unfold grados
  rw [hh]
  exact (mem_filter.mp hz).2

def leido (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (a : Puerto) :=
  ∑ i ∈ (parAbierto X D pos lam mu a).claves with
    leePuerto E D pos lam mu a i = (firma D v t).cadena a, (parAbierto X D pos lam mu a).peso i

theorem extrae (E : Etiquetas X) (hq : D.q = 0) (hv : v ∈ enlaces D) (t : Bool × Bool)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      fichasRed E D ⟨pos,lam,mu,b,a⟩ = firma D v t,
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ D.primeros, leido E D v t pos lam mu p := by
  rw [← prod_attach D.primeros (leido E D v t pos lam mu),← univ_eq_attach]
  refine Abiertas.filtroProducto (fun p : D.primeros => parAbierto X D pos lam mu p)
    (fun p a => leePuerto E D pos lam mu p a = (firma D v t).cadena p) _ ?_
  intro a
  have hh (p) (hp : p ∈ D.primeros) :
      (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
        leePuerto E D pos lam mu p (a ⟨p,hp⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp]
  constructor
  · intro h p
    rw [← hh p p.property,h]
  intro h
  refine congrArg₂ (Ficha.mk (D:=D)) ?_ ?_
  · funext j
    exact (Nat.not_lt_zero j.val (hq ▸ j.isLt)).elim
  funext p
  by_cases hp : p ∈ D.primeros
  · rw [dif_pos hp]
    exact h ⟨p,hp⟩
  have hn : p ≠ v := by
    rintro rfl
    exact hp (mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.2⟩)
  simp [fichasRed,hp,firma,Vacio.clave,hn,giraCero]

theorem desarma (E : Etiquetas X) (hq : D.q = 0) (hv : v ∈ enlaces D) (t : Bool × Bool) :
    pieza E D v t =
      ∑ pos : Fin D.q → Fin T.n × Fin T.n, ∑ lam ∈ asigna T D, ∑ mu ∈ D.lineasMarca T,
        Paralelas.factor T D * ∏ p ∈ D.primeros, leido E D v t pos lam mu p := by
  letI : IsEmpty (Fin D.q) := ⟨fun i => (Nat.not_lt_zero i.val (hq ▸ i.isLt)).elim⟩
  unfold pieza
  rw [sum_filter]
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => sum_congr rfl fun mu _ => ?_
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  simp only [terminoAbierto,escalaPaq,cruzaPaq,sum_product]
  conv_rhs => rw [← Abiertas.sinSitios A (∏ p ∈ D.primeros, leido E D v t pos lam mu p),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← extrae E hq hv t pos lam mu b,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [Paralelas.factor,mul_assoc,A]

theorem evaluaPar {E : Etiquetas X} (he : regular E) (e : ℝ) (x y : Linea) (u : Tipo)
    (i j : Bool) (p : Puerto) (t : Bool × Bool) (ht : u = .identidad → p ≠ v) :
    (∑ k ∈ (paqueteParZ (X:=X) e x y u i j).claves with
        codigoParZ E e x y u i j k = gira i j ((Vacio.clave D v t).cadena p),
      (paqueteParZ (X:=X) e x y u i j).peso k) =
      orienta e x y u i j (campoLeido E ((Vacio.clave D v t).cadena p)) := by
  cases u with
  | identidad =>
    rw [show (Vacio.clave D v t).cadena p = elemental by simp [Vacio.clave,ht rfl],giraCero]
    cases i <;> cases j <;> simp [paqueteParZ,codigoParZ,atomoPaq,orienta]
  | campo =>
    have hr (k) := revierte (D:=D) (he y x k) v p t
    cases i <;> cases j <;>
      simp [paqueteParZ,codigoParZ,escalaPaq,orienta,gira,hr,campoLeido,mul_sum]

def campo (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool)
    (a : Puerto) := campoLeido E ((Vacio.clave D v t).cadena a)

theorem evalua {E : Etiquetas X} (he : regular E) (hv : v ∈ enlaces D) (t : Bool × Bool)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (a : Puerto) :
    leido E D v t pos lam mu a = entrada T D pos lam mu a (campo E D v t a) :=
  evaluaPar (D:=D) (v:=v) he (D.entrada T pos lam mu a) (D.lineaP T pos lam mu a)
    (D.lineaP T pos lam mu (D.par a)) (D.tipo a) a.esNudo (D.par a).esNudo a t
    (by rintro hi rfl; rw [(mem_filter.mp hv).2.1] at hi; contradiction)

end Fichas

section Ejes

structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  marca : D.marca ≠ none
  cero : D.q = 0

theorem nudo (h : Forma D) (ha : a ∈ D.Puertos) (hn : a ≠ .marca) :
    ∃ k i, a = .nudo k i ∧ k < D.m := by
  cases a with
  | nudo k i => exact ⟨k,i,rfl,((nudo_mem D k i).mp ha).1⟩
  | marca => contradiction
  | sitio i F => exact (Nat.not_lt_zero i (h.cero ▸ ((sitio_mem D i F).mp ha).1)).elim

theorem entreNudos (h : Forma D) (ha : a ∈ D.primeros.erase (primero D)) :
    D.tipo a = .campo ∧ a.esNudo = true ∧ (D.par a).esNudo = true := by
  obtain ⟨hn,hn'⟩ := ajeno h.valida ha
  have hp := (mem_filter.mp (mem_of_mem_erase ha)).1
  obtain ⟨_,_,he,_⟩ := nudo h hp hn
  obtain ⟨_,_,he',_⟩ := nudo h (v_par h.valida hp).1 hn'
  have h₁ : a.esNudo = true := by rw [he]; rfl
  have h₂ : (D.par a).esNudo = true := by rw [he']; rfl
  refine ⟨?_,h₁,h₂⟩
  cases ht : D.tipo a with
  | campo => rfl
  | identidad => exact ((v_ident h.valida hp ht).2 ⟨h₁,h₂⟩).elim

theorem base (D : Diagrama) (t : Bool × Bool) (ha : a ≠ v) :
    campo (Balance.motor Y).etiquetas D v t a = Ordinarios.nucleo Y := by
  funext x y
  rw [campo,show (Vacio.clave D v t).cadena a = elemental by simp [Vacio.clave,ha]]
  exact Vacio.campoElemental Y x y

theorem ejePar (h : Forma D) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ)
    (mu : ℤ) (ha : a ∈ D.primeros)
    (hne : entrada (Balance.motor Y).T D pos lam mu a (Ordinarios.nucleo Y) ≠ 0) :
    Extremos.eje (D.famP a) ∧ Extremos.eje (D.famP (D.par a)) := by
  have hp := (mem_filter.mp ha).1
  have hp' := (v_par h.valida hp).1
  cases ht : D.tipo a with
  | identidad =>
    obtain ⟨he,hk⟩ := v_ident h.valida hp ht
    rw [he,and_self]
    by_cases hm : a = .marca
    · subst a
      exact Extremos.marcaEje h.valida hp
    by_cases hm' : D.par a = .marca
    · rw [← he,hm']
      exact Extremos.marcaEje h.valida (hm' ▸ hp')
    obtain ⟨_,_,h₁,_⟩ := nudo h hp hm
    obtain ⟨_,_,h₂,_⟩ := nudo h hp' hm'
    exact (hk ⟨by rw [h₁]; rfl,by rw [h₂]; rfl⟩).elim
  | campo =>
    by_contra hn
    let x := D.lineaP (Balance.motor Y).T pos lam mu a
    let y := D.lineaP (Balance.motor Y).T pos lam mu (D.par a)
    have he : ¬Extremos.eje x.1 ∨ ¬Extremos.eje y.1 := by
      simpa only [x,y,ReinasPuente.Fondo.lineaPrimera] using not_and_or.mp hn
    apply hne
    change orienta _ x y _ _ _ _ = 0
    cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
      simp [orienta,ht,Ordinarios.nucleo,Lineal.cero Y x y he,Lineal.cero Y y x he.symm]

def Axial (D : Diagrama) := ∀ k : Fin D.m, Extremos.eje (D.fam k)

/-- La arista insertada puede usar dos puertos del mismo nudo. Si el nudo
fuera oblicuo, sus tres primeros puertos tendrían que pertenecer a ese par. -/
theorem fuerza (h : Forma D) (v : Puerto) (t : Bool × Bool)
    (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hne : (∏ a ∈ D.primeros, entrada (Balance.motor Y).T D pos lam mu a
      (campo (Balance.motor Y).etiquetas D v t a)) ≠ 0) : Axial D := by
  have he (a) (ha : a ∈ D.primeros) (hn : a ≠ v) :
      Extremos.eje (D.famP a) ∧ Extremos.eje (D.famP (D.par a)) := by
    apply ejePar Y h pos lam mu ha
    rw [← base Y D t hn]
    exact fun hz => hne (prod_eq_zero ha hz)
  intro k
  by_contra hk
  have ht (i : ℕ) (hi : i < 3) : Puerto.nudo k i ∈ ({v,D.par v} : Finset Puerto) := by
    let q := Puerto.nudo k i
    have hp : q ∈ D.Puertos := (nudo_mem D k i).mpr ⟨k.isLt,hi.trans_le (v_puertos h.valida k.isLt)⟩
    obtain ⟨hp',hinv,hne',_⟩ := v_par h.valida hp
    by_cases ho : q.orden < (D.par q).orden
    · have hv : q = v := by
        by_contra hn
        exact hk (he q (mem_filter.mpr ⟨hp,ho⟩) hn).1
      exact mem_insert.mpr (Or.inl hv)
    have ho' : (D.par q).orden < (D.par (D.par q)).orden := by
      rw [hinv]
      have hl : (D.par q).orden ≠ q.orden := fun e => hne' (orden_inj e)
      omega
    have hv : D.par q = v := by
      by_contra hn
      have := (he _ (mem_filter.mpr ⟨hp',ho'⟩) hn).2
      rw [hinv] at this
      exact hk this
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hinv.symm.trans (congrArg D.par hv))))
  have hsub : ({Puerto.nudo k 0,.nudo k 1,.nudo k 2} : Finset Puerto) ⊆ {v,D.par v} := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> exact ht _ (by decide)
  have hlo := card_le_card hsub
  have hhi := card_insert_le v {D.par v}
  simp only [card_insert_of_not_mem (by simp : Puerto.nudo k 0 ∉ ({.nudo k 1,.nudo k 2} : Finset Puerto)),
    card_insert_of_not_mem (by simp : Puerto.nudo k 1 ∉ ({.nudo k 2} : Finset Puerto)),
    card_singleton] at hlo hhi
  omega

end Ejes

section Contraccion

theorem soporteMarca (h : Forma D) :
    D.lineasMarca T = T.lineas (D.marca.getD .R) := by
  obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp ((marca_mem D).mp (marcada h.marca))
  simp [Diagrama.lineasMarca,hF]

theorem vivaMarca (h : Forma D) {mu : ℤ} (hm : mu ∈ D.lineasMarca (Balance.motor Y).T) :
    (D.marca.getD .R,mu) ∈ soporte n L := by
  rw [soporteMarca h] at hm
  exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.marca.getD .R,mu)).mp hm

theorem viva (h : Forma D) (pos : Fin D.q → Fin n × Fin n)
    {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D)
    (ha : a ∈ D.Puertos) (hn : a ≠ .marca) :
    D.lineaP (Balance.motor Y).T pos lam 0 a ∈ soporte n L := by
  obtain ⟨k,i,rfl,hk⟩ := nudo h ha hn
  rw [Diagrama.lineaP,dif_pos hk]
  exact Vacio.vigente Y hl ⟨k,hk⟩

def constante (s : ℕ) (F G : Fam) :=
  Ordinarios.par (Ordinarios.natural F) (Ordinarios.natural G) / (s:ℂ)

theorem nucleo {x y : Linea} (hx : x ∈ soporte n L) (hy : y ∈ soporte n L) :
    Ordinarios.nucleo Y x y = constante s x.1 y.1 := by
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  rw [constante,eq_div_iff hs,mul_comm,Ordinarios.escala Y,Ordinarios.canonico Y hx hy]

def peso (D : Diagrama) (s : ℕ) : ℂ :=
  ReinasRetorno.Marca.signo D * (if D.tipo .marca = .identidad then 1
    else -((s:ℂ) * constante s (D.famP .marca) (D.famP (D.par .marca))))

/-- Sumada una identidad de la marca queda uno. En caso de campo
elemental queda una constante de las dos familias, con su signo. -/
theorem cabeza (h : Forma D) (pos : Fin D.q → Fin n × Fin n)
    {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D) :
    ReinasRetorno.Marca.cabeza (Balance.motor Y).T D (soporte n R) (soporte n C) s
      (D.lineaP (Balance.motor Y).T pos lam 0 (D.par .marca)) = peso D s := by
  let T := (Balance.motor Y).T
  let F := D.marca.getD .R
  let x := D.lineaP T pos lam 0 (D.par .marca)
  have hm := marcada h.marca
  obtain ⟨hp,_,hn,_⟩ := v_par h.valida hm
  have hx : x ∈ soporte n L := viva Y h pos hl hp hn
  have hF : x.1 = D.famP (D.par .marca) := by simp only [x,ReinasPuente.Fondo.lineaPrimera]
  rw [← sumaExtremo h.valida h.marca (separadas n Y.H.separa)]
  rw [sum_congr rfl (fun mu _ =>
    ReinasRetorno.Marca.extremo h.valida h.marca (separadas n Y.H.separa)
      (s:ℝ) (T:=T) pos lam mu),← mul_sum,peso]
  congr 1
  by_cases hi : D.tipo .marca = .identidad
  · have he : x.1 = F := hF.trans (v_ident h.valida hm hi).1
    have hz : x.2 ∈ D.lineasMarca T := by
      rw [soporteMarca h,← show x.1 = D.marca.getD .R from he]
      exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) x).mpr hx
    simp only [hi,if_true,ReinasRetorno.Marca.sumaDelta]
    exact if_pos ⟨he.symm,hz⟩
  have ht : Extremos.eje F := Extremos.marcaEje h.valida hm
  have hc : (D.lineasMarca T).card = s := by
    rw [soporteMarca h]
    exact Ordinarios.tamEje Y _ ht
  have he (mu) (hμ : mu ∈ D.lineasMarca T) :
      Ordinarios.nucleo Y (F,mu) x = constante s (D.famP .marca) (D.famP (D.par .marca)) :=
    (nucleo Y (vivaMarca Y h hμ) hx).trans (by rw [hF]; rfl)
  simp only [hi,if_false,sum_neg_distrib]
  change -(∑ mu ∈ D.lineasMarca T, Ordinarios.nucleo Y (F,mu) x) = _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc]

def escala (r : ℝ) (t : Bool × Bool) : ℂ :=
  if t.1 = false ∧ t.2 = false then ((2*r:ℝ):ℂ) else 0

theorem insertada (hN : 0 < ordenInsercion J n) (D : Diagrama) (v : Puerto) (t : Bool × Bool)
    {x y : Linea} (hx : x ∈ Vacio.eje n R C) (hy : y ∈ Vacio.eje n R C) :
    campo (Balance.motor Y).etiquetas D v t v x y = escala r t * Vacio.H Y x y := by
  rw [campo,show (Vacio.clave D v t).cadena v = modelo t.1 t.2 by simp [Vacio.clave],
    Vacio.campoInsertado Y hN t.1 t.2 hx hy]
  simp [escala,ite_mul]

theorem toca (h : Forma D) (hv : primero D ∈ enlaces D)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (f : Linea → Linea → ℂ) :
    entrada T D pos lam mu (primero D) f =
      -1 * f (D.marca.getD .R,mu) (D.lineaP T pos lam 0 (D.par .marca)) := by
  obtain ⟨hp,hi,hn,ht⟩ := v_par h.valida (marcada h.marca)
  obtain ⟨_,_,he,_⟩ := nudo h hp hn
  have h₁ : (D.par .marca).esNudo = true := by rw [he]; rfl
  have h₂ : D.tipo .marca = .campo := (ReinasTerna.Puerto.orientacion h.valida h.marca).1.mp hv
  have h₃ : D.lineaP T pos lam mu .marca = (D.marca.getD .R,mu) := rfl
  unfold primero
  split <;> simp only [entrada,hi,ht,h₁,h₂,h₃,independiente pos lam mu hn,
    show Puerto.marca.esNudo = false by rfl,orienta]

/-- Inserción incidente a la marca. El otro extremo es axial y se contrae
el margen de su familia antes del producto restante. -/
theorem insercionMarca (hN : 0 < ordenInsercion J n) (h : Forma D) (ha : Axial D)
    (hv : primero D ∈ enlaces D) (t : Bool × Bool) (pos : Fin D.q → Fin n × Fin n)
    {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D) :
    let M := Balance.motor Y
    ∑ mu ∈ D.lineasMarca M.T, entrada M.T D pos lam mu (primero D)
      (campo M.etiquetas D (primero D) t (primero D)) = 0 := by
  intro M
  let F := D.marca.getD .R
  let x := D.lineaP M.T pos lam 0 (D.par .marca)
  have hm := marcada h.marca
  obtain ⟨hp,_,hn,_⟩ := v_par h.valida hm
  obtain ⟨k,i,he,hk⟩ := nudo h hp hn
  have hx : x ∈ Vacio.eje n R C := Vacio.enEje Y (viva Y h pos hl hp hn) (by
    rw [ReinasPuente.Fondo.lineaPrimera,he]
    exact ha ⟨k,hk⟩)
  have hf : Extremos.eje F := Extremos.marcaEje h.valida hm
  rw [soporteMarca h]
  refine Eq.trans ?_ (ReinasUnion.Terminal.sale Y hN hx F hf t.1 t.2 true (-1))
  refine sum_congr rfl fun mu _ => ?_
  rw [toca h hv,campo,show (Vacio.clave D (primero D) t).cadena (primero D) = modelo t.1 t.2
    by simp [Vacio.clave]]
  rfl

/-- Una vez retirada la marca quedan sólo pares entre nudos. Cada factor
elemental es constante respecto de todas las etiquetas de los nudos. -/
theorem entre (h : Forma D) (t : Bool × Bool)
    (pos : Fin D.q → Fin n × Fin n) {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D)
    (ha : a ∈ (D.primeros.erase (primero D)).erase v) :
    entrada (Balance.motor Y).T D pos lam 0 a (campo (Balance.motor Y).etiquetas D v t a) =
      constante s (D.famP a) (D.famP (D.par a)) := by
  obtain ⟨hn,hp⟩ := mem_erase.mp ha
  obtain ⟨ht,hi,hj⟩ := entreNudos h hp
  have hm := (mem_filter.mp (mem_of_mem_erase hp)).1
  obtain ⟨h₁,h₂⟩ := ajeno h.valida hp
  have hx := viva Y h pos hl hm h₁
  have hy := viva Y h pos hl (v_par h.valida hm).1 h₂
  rw [base Y D t hn]
  simp only [entrada,ht,hi,hj,orienta,nucleo Y hx hy,ReinasPuente.Fondo.lineaPrimera]

theorem interior (hN : 0 < ordenInsercion J n) (h : Forma D) (ha : Axial D)
    (hv : v ∈ D.primeros.erase (primero D)) (t : Bool × Bool)
    (pos : Fin D.q → Fin n × Fin n) :
    let M := Balance.motor Y
    ∑ lam ∈ asigna M.T D, entrada M.T D pos lam 0 v (campo M.etiquetas D v t v) = 0 := by
  intro M
  have hp := (mem_filter.mp (mem_of_mem_erase hv)).1
  obtain ⟨hn,hn'⟩ := ajeno h.valida hv
  obtain ⟨k,i,hk,h₁⟩ := nudo h hp hn
  obtain ⟨l,j,hl,h₂⟩ := nudo h (v_par h.valida hp).1 hn'
  obtain ⟨ht,hi,hj⟩ := entreNudos h hv
  let a : Fin D.m := ⟨k,h₁⟩
  let b : Fin D.m := ⟨l,h₂⟩
  have he (lam) (hm : lam ∈ asigna M.T D) :
      entrada M.T D pos lam 0 v (campo M.etiquetas D v t v) =
        escala r t * Vacio.H Y (D.fam a,lam a) (D.fam b,lam b) := by
    simp only [entrada,ht,hi,hj,orienta]
    have hx : D.lineaP M.T pos lam 0 v = (D.fam a,lam a) := by
      rw [hk,Diagrama.lineaP,dif_pos h₁]
    have hy : D.lineaP M.T pos lam 0 (D.par v) = (D.fam b,lam b) := by
      rw [hl,Diagrama.lineaP,dif_pos h₂]
    rw [hx,hy]
    exact insertada Y hN D v t (Vacio.enEje Y (Vacio.vigente Y hm a) (ha a))
      (Vacio.enEje Y (Vacio.vigente Y hm b) (ha b))
  rw [sum_congr rfl he,← mul_sum,Vacio.centra Y a b (ha a) (ha b),mul_zero]

theorem contraccion (hN : 0 < ordenInsercion J n) (h : Forma D) (ha : Axial D)
    (hv : v ∈ enlaces D) (t : Bool × Bool) (pos : Fin D.q → Fin n × Fin n) :
    let M := Balance.motor Y
    ∑ lam ∈ asigna M.T D, ∑ mu ∈ D.lineasMarca M.T,
      ∏ a ∈ D.primeros, entrada M.T D pos lam mu a (campo M.etiquetas D v t a) = 0 := by
  intro M
  by_cases he : v = primero D
  · subst v
    refine sum_eq_zero fun lam hl => ?_
    let f := campo M.etiquetas D (primero D) t
    have eq (mu : ℤ) :
        (∏ a ∈ D.primeros, entrada M.T D pos lam mu a (f a)) =
        entrada M.T D pos lam mu (primero D) (f (primero D)) *
          ReinasRetorno.Marca.resto M.T D pos lam f := by
      rw [← mul_prod_erase _ _ (primeroMem h.valida h.marca)]
      congr 1
      refine prod_congr rfl fun a hm => ?_
      obtain ⟨h₁,h₂⟩ := ajeno h.valida hm
      simp only [entrada,Diagrama.entrada,independiente (T:=M.T) pos lam mu h₁,
        independiente (T:=M.T) pos lam mu h₂]
    rw [sum_congr rfl (fun mu _ => eq mu),← sum_mul]
    exact mul_eq_zero_of_left (insercionMarca Y hN h ha hv t pos hl) _
  have hm : v ∈ D.primeros.erase (primero D) :=
    mem_erase.mpr ⟨he,mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.2⟩⟩
  let f := campo M.etiquetas D v t
  let c := ∏ a ∈ (D.primeros.erase (primero D)).erase v,
    constante s (D.famP a) (D.famP (D.par a))
  have eq (lam) (hl : lam ∈ asigna M.T D) :
      (∑ mu ∈ D.lineasMarca M.T, ∏ a ∈ D.primeros, entrada M.T D pos lam mu a (f a)) =
        peso D s * (entrada M.T D pos lam 0 v (f v) * c) := by
    rw [sumaMarca (T:=M.T) h.valida h.marca (separadas n Y.H.separa) (s:ℝ) pos lam f
      (base Y D t (Ne.symm he)),
      cabeza Y h pos hl,ReinasRetorno.Marca.resto,← mul_prod_erase _ _ hm]
    exact congrArg (fun z => peso D s * (entrada M.T D pos lam 0 v (f v) * z))
      (prod_congr rfl fun _ ho => entre Y h t pos hl ho)
  rw [sum_congr rfl eq,← mul_sum,← sum_mul]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (interior Y hN h ha hm t pos) _)

end Contraccion

theorem sinPieza (hN : 0 < ordenInsercion J n) (h : Forma D)
    (hv : v ∈ enlaces D) (t : Bool × Bool) :
    pieza (Balance.motor Y).etiquetas D v t = 0 := by
  rw [desarma _ h.cero hv]
  refine sum_eq_zero fun pos _ => ?_
  simp only [evalua (Vacio.fisica Y) hv,← mul_sum]
  apply mul_eq_zero_of_right
  by_cases ha : Axial D
  · exact contraccion Y hN h ha hv t pos
  exact sum_eq_zero fun lam _ => sum_eq_zero fun mu _ => by
    by_contra hn
    exact ha (fuerza Y h v t pos lam mu hn)

theorem sinDiagrama (hN : 0 < ordenInsercion J n) (h : Forma D) (g : ℕ) :
    let M := Balance.motor Y
    porGrados (redAbierta M.X D) (grados (fichasRed M.etiquetas) D) 1 g = 0 := by
  dsimp only
  rw [separa (Vacio.fisica Y) h.cero]
  exact sum_eq_zero fun z hz => sinPieza Y hN h (mem_product.mp (mem_filter.mp hz).1).1 z.2

theorem sinRedes (hN : 0 < ordenInsercion J n) (j g : ℕ) :
    let M := Balance.motor Y
    redes M.X (grados (fichasRed M.etiquetas))
      ((sumasFinitas j M.T).2.choose.filter fun d => d.q = 0) 1 g = 0 := by
  dsimp only [redes]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hm,hq⟩ := mem_filter.mp hd
  obtain ⟨hv,_,h,_⟩ := ((sumasFinitas j (Balance.motor Y).T).2.choose_spec.1 d).mp hm
  exact sinDiagrama Y hN ⟨hv,h,hq⟩ g

/-- La lectura de la serie marcada se anula para cualquier grado auxiliar
y cualquier corte del catálogo en la rama con inserciones. -/
theorem serie (hN : 0 < ordenInsercion J n) (g l : ℕ) :
    ReinasUnica.lee (ReinasUnica.serieV (Balance.motor Y) l) 1 g = 0 := by
  rw [Lineal.marcada Y g l]
  simp only [sinRedes Y hN,sum_const_zero,mul_zero]

/-- Firma original de la anulación marcada. -/
theorem linealV : ReinasUnion.Fila.LinealV Y := by
  dsimp only [ReinasUnion.Fila.LinealV]
  intro hN g _
  exact (Lineal.marcada Y g (1+3*g)).symm.trans (serie Y hN g (1+3*g))

theorem lineales : ReinasUnion.Identidad.Lineales Y :=
  (ReinasUnion.Fila.lineales Y).mpr (linealV Y)

end
end ReinasCierreDos.Marca

