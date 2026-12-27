import ReinasCatalogo

/-! Un sitio y un nudo cúbico. Se distinguen un enlace mixto y sus dos
puertos. Los otros cuatro puertos se emparejan por la tabla ya comprobada
de Uno. En el caso libre sólo se conserva el emparejamiento con vuelta. -/
namespace ReinasNudos.Sitio
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasRamas ReinasFisica ReinasFisica.UnSitio
open ReinasEtiquetas ReinasCatalogo
open ReinasCatalogo.Uno (Pareo pareja)
open ReinasFisica.Ordinarios (par natural signo arco)
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400

abbrev S := Fam × Fam × Fam
abbrev T := Fin 3 × Fin 3 × Fin 3
abbrev Modo := Fam ⊕ Pareo
abbrev Idx := Bool ⊕ Fam

def sitios (s : S) : Prop :=
  s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1.codigo < s.2.2.codigo

def nudos (t : T) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2

def S₀ := univ.filter sitios
def T₀ := univ.filter nudos

def familia (s : S) : Modo → Fam
  | .inl k => k
  | .inr _ => s.1

def forma : Modo → Pareo
  | .inl _ => .ejes
  | .inr p => p

def columna : Modo → Tipo
  | .inl _ => .campo
  | .inr _ => .identidad

def gira (m : Modo) : Idx → Idx
  | .inl b => .inl (!b)
  | .inr i => .inr (pareja (forma m) i)

def tipo (m : Modo) : Idx → Tipo
  | .inl _ => columna m
  | .inr _ => .campo

def P (s : S) (t : T) : Idx → Puerto
  | .inl false => .sitio 0 s.1
  | .inl true => .nudo 0 t.1
  | .inr .R => .sitio 0 s.2.1
  | .inr .C => .sitio 0 s.2.2
  | .inr .D => .nudo 0 t.2.1
  | .inr .A => .nudo 0 t.2.2

def red (s : S) (t : T) (m : Modo) : Diagrama where
  q := 1
  dirs i := if i = 0 then {s.1,s.2.1,s.2.2} else ∅
  m := 1
  fam k := if k = 0 then familia s m else .R
  puertos k := if k = 0 then 3 else 0
  marca := none
  par a := if h : ∃ i, P s t i = a then P s t (gira m h.choose) else a
  tipo a := if h : ∃ i, P s t i = a then tipo m h.choose else .identidad

variable {s : S} {t : T} {m : Modo} {D : Diagrama}
    (hs : sitios s) (ht : nudos t)

theorem distintosS (h : sitios s) : s.2.1 ≠ s.2.2 :=
  fun e => (Nat.ne_of_lt h.2.2) (congrArg Fam.codigo e)

theorem distintosT (h : nudos t) : t.2.1 ≠ t.2.2 := ne_of_lt h.2.2

theorem cubreTres (h : nudos t) (a : Fin 3) : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by
  have := h.1
  have := h.2.1
  have := h.2.2
  omega

include hs ht
theorem iny : Function.Injective (P s t) := by
  have h₁ := hs.1
  have h₂ := hs.2.1
  have h₃ := distintosS hs
  have h₄ := ht.1
  have h₅ := ht.2.1
  have h₆ := distintosT ht
  rintro (i|i) (j|j) <;> cases i <;> cases j <;>
    simp [P,h₁,h₂,h₃,h₄,h₅,h₆,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,
      Ne.symm h₄,Ne.symm h₅,Ne.symm h₆] <;> omega

theorem regla (m : Modo) (i : Idx) :
    (red s t m).par (P s t i) = P s t (gira m i) ∧
    (red s t m).tipo (P s t i) = tipo m i := by
  have h : ∃ j, P s t j = P s t i := ⟨i,rfl⟩
  simp only [red,dif_pos h,iny hs ht h.choose_spec,and_self]

omit hs ht in
theorem dentro (s : S) (t : T) (m : Modo) (i : Idx) : P s t i ∈ (red s t m).Puertos := by
  rcases i with b|F
  · cases b <;> simp [P,sitio_mem,nudo_mem,red,Fin.isLt]
  · cases F <;> simp [P,sitio_mem,nudo_mem,red,Fin.isLt]

omit hs in
theorem todos {a : Puerto} (ha : a ∈ (red s t m).Puertos) : ∃ i, P s t i = a := by
  cases a with
  | marca => simp [marca_mem,red] at ha
  | sitio i F =>
    obtain ⟨hi,hF⟩ := (sitio_mem _ _ _).mp ha
    change i < 1 at hi
    have hi' : i = 0 := by omega
    subst i
    simp [red] at hF
    rcases hF with rfl|rfl|rfl
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inr .R,rfl⟩
    · exact ⟨.inr .C,rfl⟩
  | nudo k r =>
    obtain ⟨hk,hr⟩ := (nudo_mem _ _ _).mp ha
    change k < 1 at hk
    have hk' : k = 0 := by omega
    subst k
    change r < 3 at hr
    have he := cubreTres ht ⟨r,hr⟩
    rcases he with he|he|he
    · exact ⟨.inl true,congrArg (Puerto.nudo 0) (congrArg Fin.val he.symm)⟩
    · exact ⟨.inr .D,congrArg (Puerto.nudo 0) (congrArg Fin.val he.symm)⟩
    · exact ⟨.inr .A,congrArg (Puerto.nudo 0) (congrArg Fin.val he.symm)⟩

omit hs ht in
theorem vuelta (m : Modo) (i : Idx) :
    gira m (gira m i) = i ∧ gira m i ≠ i ∧ tipo m (gira m i) = tipo m i := by
  rcases i with b|F
  · cases b <;> simp [gira,tipo]
  simp [gira,tipo,(Uno.vuelve (forma m) F).1,(Uno.vuelve (forma m) F).2]

theorem valida (m : Modo) : (red s t m).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 1 at hi
    left
    rw [show i = 0 by omega]
    simp [red,hs.1,hs.2.1,distintosS hs]
  · intro i hi
    change 1 ≤ i at hi
    simp [red,show i ≠ 0 by omega]
  · intro k hk
    change k < 1 at hk
    simp [red,show k = 0 by omega]
  · intro k hk
    change 1 ≤ k at hk
    simp [red,show k ≠ 0 by omega]
  · intro F hF
    cases hF
  · intro a ha
    obtain ⟨i,rfl⟩ := todos ht ha
    obtain ⟨h₁,h₂,h₃⟩ := vuelta m i
    rw [(regla hs ht m i).1,(regla hs ht m (gira m i)).1,h₁,
      (regla hs ht m (gira m i)).2,(regla hs ht m i).2]
    exact ⟨dentro _ _ _ _,rfl,fun e => h₂ (iny hs ht e),h₃⟩
  · intro a ha
    have he : ¬∃ i, P s t i = a := by
      rintro ⟨i,rfl⟩
      exact ha (dentro _ _ _ _)
    simp only [red,dif_neg he,and_self]
  · intro a ha
    obtain ⟨i,rfl⟩ := todos ht ha
    rw [(regla hs ht m i).1,(regla hs ht m i).2]
    rcases i with b|F
    · cases b <;> cases m <;> simp [gira,tipo,columna,P,red,familia,Diagrama.famP,Puerto.esNudo]
    simp [tipo]

theorem conexa (m : Modo) : (red s t m).Conexo := by
  refine ⟨⟨_,dentro _ _ _ (.inl false)⟩,?_⟩
  rintro Z hc ⟨p,hp,hz⟩ q hq
  have he : Vertice.sitio 0 ∈ Z ↔ Vertice.nudo 0 ∈ Z := by
    constructor
    · intro h
      have h' := hc _ (dentro s t m (.inl false)) h
      rw [(regla hs ht m _).1] at h'
      exact h'
    · intro h
      have h' := hc _ (dentro s t m (.inl true)) h
      rw [(regla hs ht m _).1] at h'
      exact h'
  have hu (a) (ha : a ∈ (red s t m).Puertos) :
      a.vertice = .sitio 0 ∨ a.vertice = .nudo 0 := by
    obtain ⟨i,rfl⟩ := todos ht ha
    rcases i with b|F
    · cases b <;> simp [P,Puerto.vertice]
    cases F <;> simp [P,Puerto.vertice]
  rcases hu p hp with h|h <;> rw [h] at hz <;>
    rcases hu q hq with h'|h' <;> rw [h'] <;> tauto

omit hs ht

def lado (s : S) (t : T) (m : Modo) (i : Idx) :=
  if (P s t i).orden < (P s t (gira m i)).orden then P s t i else P s t (gira m i)

def z : Idx := .inl false
def x : Idx := .inr .R
def y (m : Modo) : Idx := .inr (Uno.segunda (forma m))

theorem listaSeis (m : Modo) (i : Idx) :
    i = z ∨ i = gira m z ∨ i = x ∨ i = gira m x ∨ i = y m ∨ i = gira m (y m) := by
  rcases m with k|p
  · rcases i with b|F
    · cases b <;> simp [z,gira]
    cases F <;> simp [x,y,z,gira,forma,pareja,Uno.segunda]
  cases p <;> rcases i with b|F <;>
    first | (cases b <;> simp [z,gira]) | (cases F <;> simp [x,y,z,gira,forma,pareja,Uno.segunda])

include hs ht
theorem equiv (m : Modo) (i : Idx) :
    (lado s t m i = P s t i ∧ (red s t m).par (lado s t m i) = P s t (gira m i)) ∨
    (lado s t m i = P s t (gira m i) ∧ (red s t m).par (lado s t m i) = P s t i) := by
  unfold lado
  split
  · exact Or.inl ⟨rfl,(regla hs ht m i).1⟩
  · exact Or.inr ⟨rfl,by rw [(regla hs ht m _).1,(vuelta m i).1]⟩

theorem inicial (m : Modo) (i : Idx) :
    lado s t m i ∈ (red s t m).primeros ∧ (red s t m).tipo (lado s t m i) = tipo m i := by
  have hn : (P s t (gira m i)).orden ≠ (P s t i).orden :=
    fun h => (vuelta m i).2.1 (iny hs ht (orden_inj h))
  unfold lado
  split
  · rename_i h
    exact ⟨mem_filter.mpr ⟨dentro _ _ _ _,by rw [(regla hs ht _ _).1]; exact h⟩,(regla hs ht _ _).2⟩
  · refine ⟨mem_filter.mpr ⟨dentro _ _ _ _,?_⟩,(regla hs ht _ _).2.trans (vuelta m i).2.2⟩
    rw [(regla hs ht _ _).1,(vuelta m i).1]
    omega

theorem separa (i j : Idx) (m : Modo) (h : i ≠ j) (h' : i ≠ gira m j) :
    lado s t m i ≠ lado s t m j := by
  have hh : gira m i ≠ j := fun e => h' ((vuelta m i).1.symm.trans (congrArg (gira m) e))
  have hi : gira m i ≠ gira m j := fun e => h ((vuelta m i).1.symm.trans
    ((congrArg (gira m) e).trans (vuelta m j).1))
  unfold lado
  split <;> split <;> exact fun e => by have := iny hs ht e; contradiction

theorem dist (m : Modo) :
    lado s t m z ≠ lado s t m x ∧ lado s t m z ≠ lado s t m (y m) ∧
      lado s t m x ≠ lado s t m (y m) := by
  refine ⟨separa hs ht _ _ _ (by simp [z,x]) (by simp [z,x,gira]),
    separa hs ht _ _ _ (by simp [z,y]) (by simp [z,y,gira]),separa hs ht _ _ _ ?_ ?_⟩
  · unfold x y
    cases forma m <;> decide
  · simp only [x,y,gira]
    cases forma m <;> decide

theorem primeros (m : Modo) : (red s t m).primeros =
    {lado s t m z,lado s t m x,lado s t m (y m)} := by
  ext a
  simp only [mem_insert,mem_singleton]
  constructor
  · intro ha
    obtain ⟨i,rfl⟩ := todos ht (mem_filter.mp ha).1
    have ho := (mem_filter.mp ha).2
    rw [(regla hs ht m i).1] at ho
    have directo (j) (e : i = j) : P s t i = lado s t m j := by
      rw [← e,lado,if_pos ho]
    have inverso (j) (e : i = gira m j) : P s t i = lado s t m j := by
      rw [e,(vuelta m j).1] at ho
      rw [e,lado,if_neg (not_lt.mpr ho.le)]
    rcases listaSeis m i with e|e|e|e|e|e
    · exact .inl (directo _ e)
    · exact .inl (inverso _ e)
    · exact .inr (.inl (directo _ e))
    · exact .inr (.inl (inverso _ e))
    · exact .inr (.inr (directo _ e))
    · exact .inr (.inr (inverso _ e))
  rintro (rfl|rfl|rfl) <;> exact (inicial hs ht _ _).1

theorem campos (m : Modo) : enlaces (red s t m) =
    if columna m = .campo then {lado s t m z,lado s t m x,lado s t m (y m)}
      else {lado s t m x,lado s t m (y m)} := by
  have he : ((red s t m).primeros.filter fun a => (red s t m).tipo a = .campo) = enlaces (red s t m) := by
    unfold Diagrama.primeros enlaces
    rw [filter_filter]
    exact filter_congr fun _ _ => and_comm
  rw [← he,primeros hs ht]
  simp only [filter_insert,filter_singleton,(inicial hs ht m z).2,(inicial hs ht m x).2,
    (inicial hs ht m (y m)).2]
  simp only [show tipo m z = columna m from rfl,show tipo m x = Tipo.campo from rfl,
    show tipo m (y m) = Tipo.campo from rfl,if_true]

theorem libreRed (m : Modo) : libre (red s t m) 0 ↔ columna m = .campo := by
  rcases m with k|p
  · refine iff_of_true ?_ rfl
    rintro ⟨i,F,r,hi,hF,he,_⟩
    have hp := (sitio_mem _ _ _).mpr ⟨hi,hF⟩
    obtain ⟨j,hj⟩ := todos ht hp
    rw [← hj,(regla hs ht _ _).2] at he
    cases j <;> simp [tipo,columna] at he
  refine iff_of_false ?_ (by simp [columna])
  intro hl
  refine hl ⟨0,s.1,t.1,by change 0 < 1; decide,by simp [red],?_,?_⟩
  · exact (regla hs ht (.inr p) z).2
  · exact (regla hs ht (.inr p) z).1

theorem fRed (m : Modo) : (red s t m).f = if columna m = .campo then 1 else 0 := by
  rw [cuentaLibres,show (red s t m).m = 1 from rfl,range_one,filter_singleton,libreRed hs ht]
  split <;> rfl

theorem coste (m : Modo) : (red s t m).coste = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := dist hs ht m
  have hr := Primera.rangoUno (D:=red s t m) (show 1 ≤ 1 from le_rfl)
  rw [Diagrama.coste,hr,fRed hs ht,show (red s t m).k = (enlaces (red s t m)).card from rfl,
    campos hs ht,show (red s t m).q = 1 from rfl,show (red s t m).xb = 0 by simp [Diagrama.xb,red]]
  split <;> simp [h₁,h₂,h₃]

def sector := (lista Ordinarios.referencia).filter fun D => D.m = 1

theorem pertenece (m : Modo) : red s t m ∈ sector := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
  apply ((sumasFinitas 1 Ordinarios.referencia).1.choose_spec.1 _).mpr
  exact ⟨valida hs ht m,conexa hs ht m,rfl,by simpa using coste hs ht m⟩

theorem formaRed (m : Modo) : Forma (red s t m) :=
  formaLista (mem_filter.mp (pertenece hs ht m)).1

omit hs ht

section Peso

def nuc (F G : Fam) := par (natural F) (natural G)

def valor (s : S) : Modo → ℂ
  | .inl k => -nuc k s.1 / 4
  | .inr .ejes => nuc s.1 s.1 / 3
  | .inr _ => (nuc s.2.1 s.1 + nuc s.2.2 s.1) / 3

def precio (D : Diagrama) := ∑ v ∈ permitidos D, Ejes.importe D v

include hs ht
theorem sinAncla (k : Fam) : Suelto (red s t (.inl k)) (lado s t (.inl k) x) := by
  let m : Modo := .inl k
  let D := red s t m
  let v := lado s t m x
  have hf : D.f = 1 := (fRed hs ht m).trans rfl
  have hc : v ∈ enlaces D := by
    obtain ⟨hp,ht'⟩ := inicial hs ht m x
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,ht',(mem_filter.mp hp).2⟩
  have hv : v.esNudo = false ∧ (D.par v).esNudo = false := by
    change (lado s t m x).esNudo = false ∧ ((red s t m).par (lado s t m x)).esNudo = false
    rcases equiv hs ht m x with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [hb,ha] <;> exact ⟨rfl,rfl⟩
  have hz : 0 ∈ intactos D v := by
    refine mem_filter.mpr ⟨mem_range.mpr (show 0 < 1 by decide),?_⟩
    intro r hr
    have hu : Puerto.nudo 0 r ∈ D.Puertos := (nudo_mem _ _ _).mpr ⟨show 0 < 1 by decide,hr⟩
    have hn : Puerto.nudo 0 r ≠ v := fun e => by
      have hh := hv.1
      rw [← e] at hh
      contradiction
    have hl : D.par (.nudo 0 r) ≠ v := fun e => by
      have hh := hv.2
      rw [← e,(v_par (valida hs ht m) hu).2.1] at hh
      contradiction
    refine ⟨?_,hn,hl⟩
    obtain ⟨i,hi⟩ := todos ht hu
    rw [← hi]
    exact (regla hs ht m i).2.trans (by cases i <;> rfl)
  have he : intactos D v = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hz)
    intro r hr
    have hr' : r < 1 := mem_range.mp (mem_filter.mp hr).1
    exact mem_singleton.mpr (by omega)
  exact ⟨formaRed hs ht m,by change D.f ≠ 0; omega,mem_filter.mpr ⟨hc,by rw [he,hf,card_singleton]⟩⟩

theorem suelto (k : Fam) : precio (red s t (.inl k)) = valor s (.inl k) := by
  apply Ejes.cubico (sinAncla hs ht k) (F:=s.1)
  have hx := equiv hs ht (.inl k) x
  ext F
  unfold restante
  rw [mem_filter,mem_singleton]
  by_cases he : F = s.1
  · subst F
    rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [hb,ha] <;>
      simp [red,P,gira,forma,x,pareja,hs.1,hs.2.1]
  rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [hb,ha] <;>
    simp [red,P,gira,forma,x,pareja,he] <;> tauto

theorem precioAncla (p : Pareo) :
    precio (red s t (.inr p)) = valor s (.inr p) := by
  let m : Modo := .inr p
  let D := red s t m
  let a := lado s t m z
  let b := lado s t m x
  let c := lado s t m (y m)
  obtain ⟨hab,hac,hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := dist hs ht m
  have hf : D.f = 0 := (fRed hs ht m).trans rfl
  have hv : permitidos D = {b,c} := by
    rw [sinLibres (formaRed hs ht m) hf,campos hs ht m]
    exact if_neg (show columna m ≠ .campo by simp [columna,m])
  have hp : D.primeros = {a,b,c} := primeros hs ht m
  have h₁ : D.primeros.erase b = {a,c} := by
    rw [hp,erase_insert_of_ne hab]
    simp [hbc,Ne.symm hbc]
  have h₂ : D.primeros.erase c = {a,b} := by
    simp only [hp,erase_insert_of_ne hac,erase_insert_of_ne hbc,erase_singleton,insert_empty_eq]
  have ha' : arco D a = 1 := by
    have ht' : D.tipo a = .identidad := (inicial hs ht m z).2
    simp only [arco,signo,ht']
    rcases equiv hs ht m z with ⟨ho,hq⟩|⟨ho,hq⟩ <;>
      rw [show D.par a = _ from hq,show a = _ from ho] <;>
      simp [m,z,P,gira,Puerto.esNudo]
  change (∑ v ∈ permitidos D, Ejes.importe D v) = _
  rw [hv,sum_pair hbc]
  have hb' : D.tipo b = .campo := (inicial hs ht m x).2
  have hc' : D.tipo c = .campo := (inicial hs ht m (y m)).2
  have hm : D.m ≠ 0 := by change 1 ≠ 0; decide
  have hbb := equiv hs ht m x
  have hcc := equiv hs ht m (y m)
  change (b = _ ∧ D.par b = _) ∨ (b = _ ∧ D.par b = _) at hbb
  change (c = _ ∧ D.par c = _) ∨ (c = _ ∧ D.par c = _) at hcc
  simp only [Ejes.importe,Ejes.peso,if_neg hm,if_pos hf,Ejes.anclado,h₁,h₂,
    prod_insert (show a ∉ ({c}:Finset Puerto) from fun h => hac (mem_singleton.mp h)),
    prod_insert (show a ∉ ({b}:Finset Puerto) from fun h => hab (mem_singleton.mp h)),
    prod_singleton,ha',one_mul]
  simp only [arco,signo,hb',hc',if_true]
  rcases hbb with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    rcases hcc with ⟨h₅,h₆⟩|⟨h₅,h₆⟩ <;>
    rw [h₄,h₆,h₃,h₅] <;>
    cases p <;>
    simp [m,D,red,familia,forma,x,y,P,gira,pareja,Uno.segunda,Diagrama.famP,Puerto.esNudo,
      hs.1,hs.2.1,Ne.symm hs.1,Ne.symm hs.2.1,distintosS hs,Ne.symm (distintosS hs),valor,nuc,
      Ordinarios.simetria (natural s.1) (natural s.2.1),
      Ordinarios.simetria (natural s.1) (natural s.2.2)] <;> ring

theorem precioRed (m : Modo) : precio (red s t m) = valor s m := by
  rcases m with k|p
  · exact suelto hs ht k
  · exact precioAncla hs ht p

omit hs ht
end Peso

section Lectura

def marca (D : Diagrama) (F : Fam) (r : Fin 3) :=
  F ∈ D.dirs 0 ∧ D.par (.sitio 0 F) = .nudo 0 r ∧
    D.tipo (.sitio 0 F) = if D.f = 0 then .identidad else .campo

include hs ht
theorem elegida (m : Modo) : marca (red s t m) s.1 t.1 := by
  refine ⟨by simp [red],(regla hs ht m z).1,?_⟩
  have he : (red s t m).tipo (.sitio 0 s.1) = columna m := (regla hs ht m z).2
  rw [he,fRed hs ht]
  cases m <;> simp [columna]

theorem unica (m : Modo) {F : Fam} {r : Fin 3} (h : marca (red s t m) F r) :
    F = s.1 ∧ r = t.1 := by
  obtain ⟨hF,hp,he⟩ := h
  simp [red] at hF
  rw [fRed hs ht] at he
  rcases hF with rfl|rfl|rfl
  · have hx : (red s t m).par (.sitio 0 s.1) = .nudo 0 t.1 := (regla hs ht m z).1
    rw [hx] at hp
    exact ⟨rfl,Fin.ext (Puerto.nudo.inj hp).2.symm⟩
  · have hx := (regla hs ht m (.inr .R)).1
    have hu : (red s t m).tipo (.sitio 0 s.2.1) = .campo := (regla hs ht m (.inr .R)).2
    rw [hu] at he
    change (red s t m).par (.sitio 0 s.2.1) = _ at hx
    rw [hp] at hx
    cases m <;> simp [columna,gira,forma,pareja,P] at he hx
  have hx := (regla hs ht m (.inr .C)).1
  have hu : (red s t m).tipo (.sitio 0 s.2.2) = .campo := (regla hs ht m (.inr .C)).2
  rw [hu] at he
  change (red s t m).par (.sitio 0 s.2.2) = _ at hx
  rw [hp] at hx
  cases m <;> simp [columna,gira,forma,pareja,P] at he hx

theorem recupera {s' : S} {t' : T} {m m' : Modo} (hs' : sitios s') (ht' : nudos t')
    (h : red s t m = red s' t' m') : s = s' ∧ t = t' ∧ m = m' := by
  have he := elegida hs ht m
  rw [h] at he
  obtain ⟨h₁,h₂⟩ := unica hs' ht' m' he
  have ht₀ : t = t' := by
    unfold nudos at ht ht'
    have hj : t.2.1 = t'.2.1 := by omega
    have hk : t.2.2 = t'.2.2 := by omega
    exact Prod.ext h₂ (Prod.ext hj hk)
  subst t'
  have hs₀ : s = s' := by
    have hh := congrArg (fun d : Diagrama => d.dirs 0) h
    simp [red] at hh
    have ha : s.2.1 ∈ ({s'.1,s'.2.1,s'.2.2} : Finset Fam) := by rw [←hh]; simp
    have hb : s.2.2 ∈ ({s'.1,s'.2.1,s'.2.2} : Finset Fam) := by rw [←hh]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    have ha' := ha.resolve_left (fun e => hs.1 (h₁.trans e.symm))
    have hb' := hb.resolve_left (fun e => hs.2.1 (h₁.trans e.symm))
    have hlt := hs.2.2
    have hlt' := hs'.2.2
    rcases ha' with e|e <;> rcases hb' with f|f
    · rw [e,f] at hlt; omega
    · exact Prod.ext h₁ (Prod.ext e f)
    · rw [e,f] at hlt; omega
    · rw [e,f] at hlt; omega
  subst s'
  refine ⟨rfl,rfl,?_⟩
  have hc : columna m = columna m' := by
    have hh := (regla hs ht m z).2
    rw [h,(regla hs ht m' z).2] at hh
    exact hh.symm
  have hk := congrArg (fun d : Diagrama => d.fam 0) h
  have hg := (regla hs ht m x).1
  rw [h,(regla hs ht m' x).1] at hg
  have hq := iny hs ht hg
  rcases m with k|p <;> rcases m' with l|q
  · exact congrArg Sum.inl (show k = l from hk)
  · simp [columna] at hc
  · simp [columna] at hc
  · cases p <;> cases q <;> simp [gira,x,forma,pareja] at hq ⊢

omit hs ht

theorem aparece (hD : D ∈ sector) (hv : (permitidos D).Nonempty) :
    ∃ F r, marca D F r := by
  obtain ⟨hd,hm⟩ := mem_filter.mp hD
  have h := formaLista hd
  have hq := h.uno
  have ht : D.puertos 0 = 3 := by have := formas h; omega
  by_cases hf : D.f = 0
  · have hl : ¬libre D 0 := by
      rw [cuentaLibres,hm,range_one,filter_singleton] at hf
      intro e
      simp [e] at hf
    obtain ⟨i,F,r,hi,hF,he,hp⟩ := not_not.mp hl
    have hi' : i = 0 := by omega
    subst i
    have hu := (v_par h.valida ((sitio_mem D 0 F).mpr ⟨hi,hF⟩)).1
    rw [hp] at hu
    have hr := ((nudo_mem D 0 r).mp hu).2
    exact ⟨F,⟨r,by omega⟩,hF,hp,by rw [if_pos hf,he]⟩
  obtain ⟨v,hv⟩ := hv
  have hs : Suelto D v := ⟨h,hf,hv⟩
  obtain ⟨F,hF⟩ := otroSitio hs
  obtain ⟨a,ha,_,_,⟨r,hr⟩,_⟩ := patron hs hF
  have ha' := mem_of_mem_erase ha
  have he : D.tipo a = .campo := (mem_filter.mp ((UnSitio.todos hs) ▸ ha' : a ∈ enlaces D)).2.1
  obtain ⟨hp,hi,_,hc⟩ := v_par h.valida (mem_filter.mp ha').1
  have hx : D.par (.sitio 0 F) = .nudo 0 r ∧ D.tipo (.sitio 0 F) = .campo := by
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [←h₁]; exact ⟨h₂,he⟩
    rw [←h₁]; exact ⟨hi.trans h₂,hc.trans he⟩
  have hF' : F ∈ D.dirs 0 := (mem_filter.mp (show F ∈ restante D v by rw [hF];simp)).1
  have hu := (v_par h.valida ((sitio_mem D 0 F).mpr ⟨by omega,hF'⟩)).1
  rw [hx.1] at hu
  have hr' := ((nudo_mem D 0 r).mp hu).2
  exact ⟨F,⟨r,by omega⟩,hF',hx.1,by rw [if_neg hf,hx.2]⟩

theorem ordena {α : Type} [DecidableEq α] (f : α → ℕ) (hi : Function.Injective f)
    (A : Finset α) (hA : A.card = 3) {a : α} (ha : a ∈ A) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ f b < f c ∧ A = {a,b,c} := by
  have hc : (A.erase a).card = 2 := by rw [card_erase_of_mem ha,hA]
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp hc
  have hb : a ≠ b := (mem_erase.mp (show b ∈ A.erase a by rw [he]; simp)).1.symm
  have hc' : a ≠ c := (mem_erase.mp (show c ∈ A.erase a by rw [he]; simp)).1.symm
  have hu : A = {a,b,c} := by rw [← he,insert_erase ha]
  rcases lt_or_gt_of_ne (hi.ne hbc) with h|h
  · exact ⟨b,c,hb,hc',h,hu⟩
  refine ⟨c,b,hc',hb,h,?_⟩
  rw [hu]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

end Lectura

section Exhaustiva

theorem arma (hD : D ∈ sector) (hv : (permitidos D).Nonempty) :
    ∃ s ∈ S₀, ∃ t ∈ T₀, ∃ m, red s t m = D := by
  obtain ⟨F,r,hF,hp,ht⟩ := aparece hD hv
  obtain ⟨hd,hm⟩ := mem_filter.mp hD
  have h := formaLista hd
  have hq := h.uno
  have hformas := formas h
  have h₃ : D.puertos 0 = 3 := by omega
  have hc : (D.dirs 0).card = 3 := by omega
  have hin : Function.Injective Fam.codigo := by
    intro a b
    cases a <;> cases b <;> simp [Fam.codigo]
  obtain ⟨G₁,G₂,hA,hB,hAB,hdir⟩ := ordena _ hin _ hc hF
  obtain ⟨j,k,hj,hk,hjk,_⟩ := ordena Fin.val (fun _ _ e => Fin.ext e) (univ : Finset (Fin 3))
    (by simp) (mem_univ r)
  let s : S := (F,G₁,G₂)
  let t : T := (r,j,k)
  have hs : sitios s := ⟨hA,hB,hAB⟩
  have hT : nudos t := ⟨hj,hk,hjk⟩
  have hu (m : Modo) : D.Puertos = (red s t m).Puertos := by
    ext a
    cases a with
    | marca => simp [marca_mem,h.vacio,red]
    | sitio i G =>
      rw [sitio_mem,sitio_mem,hq]
      by_cases hi : i = 0
      · simp [hi,hdir,red,s]
      simp [red,hi,show ¬ i < 1 by omega]
    | nudo l u =>
      rw [nudo_mem,nudo_mem,hm]
      by_cases hl : l = 0
      · simp [hl,h₃,red]
      simp [red,hl,show ¬ l < 1 by omega]
  have hP (i : Idx) : P s t i ∈ D.Puertos := by
    rw [hu (.inl F)]
    exact dentro _ _ _ _
  have hb : D.par (.nudo 0 r) = .sitio 0 F ∧ D.tipo (.nudo 0 r) = D.tipo (.sitio 0 F) := by
    obtain ⟨_,hi,_,he⟩ := v_par h.valida (hP z)
    change D.par (D.par (.sitio 0 F)) = _ at hi
    change D.tipo (D.par (.sitio 0 F)) = _ at he
    rw [hp] at hi he
    exact ⟨hi,he⟩
  have hz (b : Bool) : D.par (P s t (.inl b)) = P s t (.inl (!b)) := by
    cases b
    · exact hp
    · exact hb.1
  have restos (i : Fam) : ∃ j : Fam, D.par (P s t (.inr i)) = P s t (.inr j) := by
    obtain ⟨ha,hi,_,_⟩ := v_par h.valida (hP (.inr i))
    rw [hu (.inl F)] at ha
    obtain ⟨b|j,he⟩ := todos hT ha
    · rw [← he,hz] at hi
      have := iny hs hT hi
      contradiction
    exact ⟨j,he.symm⟩
  choose g hg using restos
  have hi (i : Fam) : g (g i) = i := by
    have he := (v_par h.valida (hP (.inr i))).2.1
    rw [hg,hg] at he
    exact Sum.inr.inj (iny hs hT he)
  have hn (i : Fam) : g i ≠ i := fun e => (v_par h.valida (hP (.inr i))).2.2.1
    ((hg i).trans (congrArg (fun j => P s t (.inr j)) e))
  obtain ⟨p,hg'⟩ := Uno.tres g hi hn
  rw [hg'] at hg
  have hid (hf : D.f = 0) : D.fam 0 = F := by
    have he := (v_ident h.valida (hP z) (ht.trans (if_pos hf))).1
    change D.famP (D.par (.sitio 0 F)) = _ at he
    rw [hp] at he
    exact he
  have central (i : Fam) (he : D.tipo (P s t (.inr i)) = .identidad)
      (G : Fam) (hx : P s t (.inr i) = .sitio 0 G) : False := by
    have ha := hP (.inr i)
    rw [hx] at he ha
    obtain ⟨l,hl,hu'⟩ := mem_image.mp (sinIdentidadInterna h ha he)
    have hl' := mem_range.mp (mem_filter.mp hl).1
    have hz' := card_pos.mpr (show (anclas D).Nonempty from ⟨l,hl⟩)
    have := sumaAnclas D
    have hf : D.f = 0 := by omega
    rw [show l = 0 by omega,hid hf] at hu'
    have e : P s t (.inl false) = P s t (.inr i) := hu'.trans hx.symm
    have := iny hs hT e
    contradiction
  have hc' (i : Fam) : D.tipo (P s t (.inr i)) = .campo := by
    cases he : D.tipo (P s t (.inr i)) with
    | campo => rfl
    | identidad =>
      have no (j : Fam) (hj : D.tipo (P s t (.inr j)) = .identidad) :
          (P s t (.inr j)).esNudo = true := by
        cases j with
        | R => exact (central _ hj _ rfl).elim
        | C => exact (central _ hj _ rfl).elim
        | D => rfl
        | A => rfl
      have ht' := (v_par h.valida (hP (.inr i))).2.2.2.trans he
      have hn' := (v_ident h.valida (hP (.inr i)) he).2
      rw [hg] at ht' hn'
      exact (hn' ⟨no i he,no _ ht'⟩).elim
  have solo (hf : D.f ≠ 0) : p = .ejes := by
    obtain ⟨v,hv⟩ := hv
    obtain ⟨G,hG,H,_,_,hv,hv'⟩ := dosSitios (D:=D) (v:=v) ⟨h,hf,hv⟩
    rw [hv] at hv'
    rw [hdir,mem_insert,mem_insert,mem_singleton] at hG
    have hR : D.par (.sitio 0 G₁) = _ := hg .R
    have hC : D.par (.sitio 0 G₂) = _ := hg .C
    rcases hG with e|e|e
    · rw [e,hp] at hv'
      contradiction
    · rw [e,hR] at hv'
      cases p <;> simp [pareja,P] at hv' ⊢
    rw [e,hC] at hv'
    cases p <;> simp [pareja,P] at hv' ⊢
  let m : Modo := if D.f = 0 then .inr p else .inl (D.fam 0)
  have hm₁ : forma m = p := by
    unfold m
    split
    · rfl
    · exact (solo (by assumption)).symm
  have hm₂ : familia s m = D.fam 0 := by
    unfold m
    split
    · exact (hid (by assumption)).symm
    · rfl
  have hm₃ : columna m = D.tipo (.sitio 0 F) := by
    rw [ht]
    unfold m
    split <;> rfl
  have hh (a : Puerto) : (red s t m).par a = D.par a ∧ (red s t m).tipo a = D.tipo a := by
    by_cases ha : a ∈ D.Puertos
    · rw [hu m] at ha
      obtain ⟨i,rfl⟩ := todos hT ha
      rw [(regla hs hT m i).1,(regla hs hT m i).2]
      rcases i with b|j
      · refine ⟨(hz b).symm,?_⟩
        cases b
        · exact hm₃
        · exact hm₃.trans hb.2.symm
      simp only [gira,hm₁,hg,tipo,hc',and_self]
    have ha' : a ∉ (red s t m).Puertos := by rw [← hu m]; exact ha
    obtain ⟨h₁,h₂⟩ := v_fuera h.valida ha
    obtain ⟨h₃,h₄⟩ := v_fuera (valida hs hT m) ha'
    exact ⟨h₃.trans h₁.symm,h₄.trans h₂.symm⟩
  refine ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,t,mem_filter.mpr ⟨mem_univ _,hT⟩,m,
    Diagrama.ext hq.symm ?_ hm.symm ?_ ?_ h.vacio.symm (funext fun a => (hh a).1)
      (funext fun a => (hh a).2)⟩
  · funext i
    by_cases e : i = 0
    · subst i; exact hdir.symm
    simp [red,e,v_dirs h.valida (show D.q ≤ i by omega)]
  · funext l
    by_cases e : l = 0
    · subst l; exact hm₂
    simp [red,e,(v_norm h.valida (show D.m ≤ l by omega)).2]
  · funext l
    by_cases e : l = 0
    · subst l; exact h₃.symm
    simp [red,e,(v_norm h.valida (show D.m ≤ l by omega)).1]

end Exhaustiva

section Suma

def activas := sector.filter fun d => (permitidos d).Nonempty
def datos := (S₀ ×ˢ T₀) ×ˢ (univ : Finset Modo)

theorem reindexa :
    Nudos.uno = ∑ s ∈ S₀, ∑ _t ∈ T₀, ∑ m : Modo, valor s m := by
  have he : Nudos.uno = ∑ d ∈ activas, precio d := by
    symm
    change (∑ d ∈ activas, precio d) = ∑ d ∈ sector, precio d
    refine sum_subset (filter_subset _ _) fun d hd hn => ?_
    have hh : permitidos d = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hv => hn (mem_filter.mpr ⟨hd,hv⟩))
    simp [precio,hh]
  have hb : (∑ w ∈ datos, valor w.1.1 w.2) = ∑ d ∈ activas, precio d := by
    refine sum_bij (fun w _ => red w.1.1 w.1.2 w.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨s,t⟩,m⟩ h
      obtain ⟨hs,ht⟩ := mem_product.mp (mem_product.mp h).1
      have hs' := (mem_filter.mp hs).2
      have ht' := (mem_filter.mp ht).2
      refine mem_filter.mpr ⟨pertenece hs' ht' m,?_⟩
      rcases m with k|p
      · exact ⟨_,(sinAncla hs' ht' k).abre⟩
      have hf : (red s t (.inr p)).f = 0 := (fRed hs' ht' (.inr p)).trans rfl
      apply card_pos.mp
      rw [dosElecciones (formaRed hs' ht' _) hf]
      decide
    · rintro ⟨⟨s,t⟩,m⟩ h ⟨⟨s',t'⟩,m'⟩ h' he
      obtain ⟨hs,ht⟩ := mem_product.mp (mem_product.mp h).1
      obtain ⟨hs',ht'⟩ := mem_product.mp (mem_product.mp h').1
      obtain ⟨h₁,h₂,h₃⟩ := recupera (mem_filter.mp hs).2 (mem_filter.mp ht).2
        (mem_filter.mp hs').2 (mem_filter.mp ht').2 he
      exact Prod.ext (Prod.ext h₁ h₂) h₃
    · intro D hd
      obtain ⟨s,hs,t,ht,m,hm⟩ := arma (mem_filter.mp hd).1 (mem_filter.mp hd).2
      exact ⟨((s,t),m),mem_product.mpr ⟨mem_product.mpr ⟨hs,ht⟩,mem_univ _⟩,hm⟩
    · rintro ⟨⟨s,t⟩,m⟩ h
      obtain ⟨hs,ht⟩ := mem_product.mp (mem_product.mp h).1
      exact (precioRed (mem_filter.mp hs).2 (mem_filter.mp ht).2 m).symm
  rw [he,← hb,datos,sum_product,sum_product]

theorem tresT : T₀.card = 3 := by
  have he : T₀ = univ.filter (fun t : T => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2) := by
    ext t
    simp only [T₀,nudos,mem_filter]
  rw [he]
  decide

def carga (s : S) :=
  (-nuc .R s.1 - nuc .C s.1 - nuc .D s.1 - nuc .A s.1) / 4 +
    nuc s.1 s.1 / 3 + 2 * ((nuc s.2.1 s.1 + nuc s.2.2 s.1) / 3)

theorem siete (s : S) : (∑ m : Modo, valor s m) = carga s := by
  rw [Fintype.sum_sum_type,Dos.sumaFam,
    show (univ : Finset Pareo) = {.ejes,.diferencia,.suma} by decide,
    sum_insert (by decide : Pareo.ejes ∉ ({.diferencia,.suma} : Finset Pareo)),
    sum_insert (by decide : Pareo.diferencia ∉ ({.suma} : Finset Pareo)),sum_singleton]
  simp only [valor,carga]
  ring

theorem doce : (∑ s ∈ S₀, carga s) = 1/12 := by
  simp only [S₀,sum_filter,Fintype.sum_prod_type,Dos.sumaFam]
  simp [sitios,Fam.codigo]
  simp [carga,nuc,natural,Ordinarios.par]
  norm_num

theorem exacta : Nudos.uno = 1/4 := by
  rw [reindexa]
  simp only [siete,sum_const,nsmul_eq_mul,tresT,← mul_sum]
  rw [doce]
  norm_num

end Suma

end Trabajo
end
end ReinasNudos.Sitio
