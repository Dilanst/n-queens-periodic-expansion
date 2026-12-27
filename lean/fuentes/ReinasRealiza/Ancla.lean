import ReinasEnlace.Uno

/-! B5. Un único sitio y un nudo cúbico. Cada código da la familia del
nudo y las familias de los tres puertos de sitio, en el orden impuesto
por los puertos numerados del nudo. La familia repetida fija la identidad. -/
namespace ReinasRealiza.Ancla
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open ReinasNexos.Cadenas ReinasEnlace
open ReinasFisica.Ordinarios (referencia)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600

abbrev Codigo := Fam × Fam × Fam × Fam

def tabla (x : Codigo) : Fin 3 → Fam := ![x.2.1,x.2.2.1,x.2.2.2]

def guarda (F : Fam) (g : Fin 3 → Fam) : Codigo := (F,g 0,g 1,g 2)

theorem carga (F : Fam) (g : Fin 3 → Fam) : tabla (guarda F g) = g := by
  funext i
  fin_cases i <;> rfl

def bueno (F : Fam) (g : Fin 3 → Fam) : Prop := Function.Injective g ∧ ∃ i, g i = F

def axial (F : Fam) (g : Fin 3 → Fam) : Prop :=
  ∃ i, g i ≠ F ∧ Triple.ejes F ∧ Triple.ejes (g i)

instance (F : Fam) (g : Fin 3 → Fam) : Decidable (bueno F g) := by
  unfold bueno Function.Injective
  infer_instance

instance (F : Fam) (g : Fin 3 → Fam) : Decidable (axial F g) := by
  unfold axial Triple.ejes
  infer_instance

def codigos (b : Bool) := (univ : Finset Codigo).filter fun x =>
  bueno x.1 (tabla x) ∧ decide (axial x.1 (tabla x)) = b

theorem con : (codigos true).card = 24 := by decide
theorem sin : (codigos false).card = 48 := by decide

open scoped Classical
variable {F : Fam} {g : Fin 3 → Fam} {D : Diagrama} {p : Puerto}

def K (i : Fin 3) := Puerto.nudo 0 i.val
def S (g : Fin 3 → Fam) (i : Fin 3) := Puerto.sitio 0 (g i)

def junta (g : Fin 3 → Fam) : Puerto → Puerto
  | .nudo k t => if k = 0 then
      if h : t < 3 then S g ⟨t,h⟩ else .nudo k t
    else .nudo k t
  | .sitio i B => if i = 0 ∧ B ∈ univ.image g then K (Function.invFun g B) else .sitio i B
  | .marca => .marca

def letra (F : Fam) : Puerto → Fam
  | .sitio _ B => B
  | .nudo k _ => if k = 0 then F else .R
  | .marca => .R

def red (F : Fam) (g : Fin 3 → Fam) : Diagrama :=
  ⟨1,fun i => if i = 0 then univ.image g else ∅,1,
    fun k => if k = 0 then F else .R,fun k => if k = 0 then 3 else 0,none,
    junta g,fun a => if letra F a = letra F (junta g a) then .identidad else .campo⟩

theorem nudo (F : Fam) (g : Fin 3 → Fam) (i : Fin 3) : K i ∈ (red F g).Puertos :=
  (nudo_mem _ _ _).mpr ⟨Nat.zero_lt_one,i.isLt⟩

theorem sitio (F : Fam) (g : Fin 3 → Fam) (i : Fin 3) : S g i ∈ (red F g).Puertos :=
  (sitio_mem _ _ _).mpr ⟨Nat.zero_lt_one,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem cubre (hp : p ∈ (red F g).Puertos) : ∃ i, p = K i ∨ p = S g i := by
  cases p with
  | marca => simp [marca_mem,red] at hp
  | nudo k t =>
    obtain ⟨hk,ht⟩ := (nudo_mem _ _ _).mp hp
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ⟨⟨t,ht⟩,.inl rfl⟩
  | sitio i B =>
    obtain ⟨hi,hB⟩ := (sitio_mem _ _ _).mp hp
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    change B ∈ univ.image g at hB
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact ⟨j,.inr rfl⟩

theorem ida (F : Fam) (g : Fin 3 → Fam) (i : Fin 3) :
    (red F g).par (K i) = S g i := by simp [K,red,junta,i.isLt]

theorem vuelta (F : Fam) (hin : Function.Injective g) (i : Fin 3) :
    (red F g).par (S g i) = K i := by
  have hi : g i ∈ univ.image g := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  simp [S,red,junta,hi,Function.leftInverse_invFun hin i]

theorem etiqueta (F : Fam) (g : Fin 3 → Fam) (p : Puerto) :
    (red F g).famP p = letra F p := by cases p <;> rfl

theorem clase (F : Fam) (g : Fin 3 → Fam) (p : Puerto) :
    (red F g).tipo p = if (red F g).famP p = (red F g).famP ((red F g).par p)
      then .identidad else .campo := by
  rw [etiqueta,etiqueta]
  rfl

theorem fuera (hp : p ∉ (red F g).Puertos) : (red F g).par p = p := by
  cases p with
  | marca => rfl
  | sitio i B =>
    have he : ¬(i = 0 ∧ B ∈ univ.image g) := by
      rintro ⟨rfl,hB⟩
      exact hp ((sitio_mem _ _ _).mpr ⟨Nat.zero_lt_one,hB⟩)
    exact if_neg he
  | nudo k t =>
    by_cases hk : k = 0
    · subst k
      have ht : ¬t < 3 := fun ht => hp (nudo F g ⟨t,ht⟩)
      simp [red,junta,ht]
    exact if_neg hk

theorem valido (F : Fam) (hin : Function.Injective g) : (red F g).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    left
    change (univ.image g).card = 3
    rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin]
  · intro i hi
    change 1 ≤ i at hi
    simp [red,show i ≠ 0 by omega]
  · intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact le_rfl
  · intro k hk
    change 1 ≤ k at hk
    simp [red,show k ≠ 0 by omega]
  · intro B hb; cases hb
  · intro p hp
    obtain ⟨i,rfl|rfl⟩ := cubre hp
    · rw [ida,vuelta F hin]
      refine ⟨sitio _ _ _,rfl,by simp [S,K],?_⟩
      rw [clase,clase,vuelta F hin,ida]
      simp only [eq_comm]
    · rw [vuelta F hin,ida]
      refine ⟨nudo _ _ _,rfl,by simp [S,K],?_⟩
      rw [clase,clase,ida,vuelta F hin]
      simp only [eq_comm]
  · intro p hp
    exact ⟨fuera hp,by rw [clase,fuera hp,if_pos rfl]⟩
  · intro p hp he
    rw [clase] at he
    split_ifs at he with h
    · refine ⟨h.symm,?_⟩
      obtain ⟨i,rfl|rfl⟩ := cubre hp
      · rw [ida]
        simp [S,Puerto.esNudo]
      simp [S,Puerto.esNudo]

theorem conexo (F : Fam) (hin : Function.Injective g) : (red F g).Conexo := by
  refine ⟨⟨_,nudo F g 0⟩,?_⟩
  rintro T f ⟨p,hp,ht⟩ q hq
  have f₁ := f _ (nudo F g 0)
  have f₂ := f _ (sitio F g 0)
  rw [ida] at f₁
  rw [vuelta F hin] at f₂
  have hv : Vertice.nudo 0 ∈ T := by
    obtain ⟨i,rfl|rfl⟩ := cubre hp
    · exact ht
    exact f₂ ht
  obtain ⟨i,rfl|rfl⟩ := cubre hq
  · exact hv
  exact f₁ hv

theorem fijo (h : bueno F g) : (red F g).f = 0 := by
  rw [UnSitio.cuentaLibres,card_eq_zero,filter_eq_empty_iff]
  intro k hk hh
  obtain rfl : k = 0 := Nat.lt_one_iff.mp (mem_range.mp hk)
  obtain ⟨i,hi⟩ := h.2
  refine hh ⟨0,g i,i.val,Nat.zero_lt_one,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_,vuelta F h.1 i⟩
  change (red F g).tipo (S g i) = .identidad
  rw [clase,vuelta F h.1,if_pos (show (red F g).famP (S g i) = (red F g).famP (K i) from hi)]

def inicio (g : Fin 3 → Fam) (i : Fin 3) :=
  if (K i).orden < (S g i).orden then K i else S g i

theorem inyectiva (hin : Function.Injective g) : Function.Injective (inicio g) := by
  intro i j he
  unfold inicio at he
  split_ifs at he
  · exact Fin.ext (Puerto.nudo.inj he).2
  · cases he
  · cases he
  exact hin (Puerto.sitio.inj he).2

theorem tipoK (F : Fam) (g : Fin 3 → Fam) (i : Fin 3) :
    (red F g).tipo (K i) = .campo ↔ g i ≠ F := by
  rw [clase,ida]
  change (if F = g i then Tipo.identidad else .campo) = .campo ↔ _
  by_cases h : g i = F
  · simp [h]
  simp [h,Ne.symm h]

theorem tipoS (F : Fam) (hin : Function.Injective g) (i : Fin 3) :
    (red F g).tipo (S g i) = .campo ↔ g i ≠ F := by
  rw [clase,vuelta F hin]
  change (if g i = F then Tipo.identidad else .campo) = .campo ↔ _
  by_cases h : g i = F <;> simp [h]

theorem pares (F : Fam) (hin : Function.Injective g) :
    enlaces (red F g) = (univ.filter fun i => g i ≠ F).image (inicio g) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,ht,ho⟩ := mem_filter.mp hp
    obtain ⟨i,rfl|rfl⟩ := cubre hp
    · rw [ida] at ho
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(tipoK F g i).mp ht⟩,if_pos ho⟩
    rw [vuelta F hin] at ho
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(tipoS F hin i).mp ht⟩,
      if_neg (not_lt.mpr ho.le)⟩
  intro hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hf := (mem_filter.mp hi).2
  unfold inicio
  split_ifs with ho
  · exact mem_filter.mpr ⟨nudo _ _ _,(tipoK F g i).mpr hf,by rw [ida]; exact ho⟩
  have hn : (S g i).orden ≠ (K i).orden := fun h => by cases orden_inj h
  exact mem_filter.mpr ⟨sitio _ _ _,(tipoS F hin i).mpr hf,by rw [vuelta F hin]; omega⟩

theorem dos (h : bueno F g) : (red F g).k = 2 := by
  change (enlaces (red F g)).card = 2
  obtain ⟨i,rfl⟩ := h.2
  have he : (univ.filter fun j => g j ≠ g i) = univ.erase i := by
    ext j
    simp [h.1.eq_iff]
  rw [pares _ h.1,card_image_of_injective _ (inyectiva h.1),he,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem catalogo (h : bueno F g) : red F g ∈ Uno.vivos := by
  have hq : (red F g).q = 1 := rfl
  have hr := Primera.rangoUno (D:=red F g) hq.le
  have hc : (red F g).coste = 1 := by
    rw [Diagrama.coste,hr,hq,fijo h,dos h]
    norm_num [Diagrama.xb,red]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,
    by rw [hq]; decide⟩,hq⟩,?_⟩
  · exact ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
      ⟨valido _ h.1,conexo _ h.1,rfl,hc⟩
  · refine ⟨by rw [hq,dos h],?_,by omega,fun _ => fijo h⟩
    intro i j
    have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [he]
    exact mismo_refl _ _
  · intro p hp he
    have ht := (mem_filter.mp hp).2.1
    rw [clase,if_pos he] at ht
    contradiction

theorem eje (F : Fam) (hin : Function.Injective g) (i : Fin 3) :
    Uno.usa (red F g) (inicio g i) ↔ Triple.ejes F ∧ Triple.ejes (g i) := by
  unfold Uno.usa inicio
  split_ifs
  · rw [ida]
    rfl
  rw [vuelta F hin]
  exact and_comm

theorem detecta (F : Fam) (hin : Function.Injective g) : Uno.hay (red F g) ↔ axial F g := by
  rw [Uno.hay,pares F hin]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨i,(mem_filter.mp hi).2,(eje F hin i).mp he⟩
  rintro ⟨i,hi,he⟩
  exact ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩,(eje F hin i).mpr he⟩

/-- La orientación del enlace no afecta al criterio de supervivencia. -/
theorem diferentes (h : D ∈ Uno.vivos) (hp : p ∈ D.Puertos) (ht : D.tipo p = .campo) :
    D.famP p ≠ D.famP (D.par p) := by
  obtain ⟨hl,hd⟩ := mem_filter.mp h
  have hv := (Uno.forma hl).1.valida
  obtain ⟨hq,hi,hn,hc⟩ := v_par hv hp
  by_cases ho : p.orden < (D.par p).orden
  · exact hd _ (mem_filter.mpr ⟨hp,ht,ho⟩)
  have he : p.orden ≠ (D.par p).orden := fun e => hn (orden_inj e).symm
  have hw := hd (D.par p) (mem_filter.mpr ⟨hq,hc.trans ht,by rw [hi]; omega⟩)
  rw [hi] at hw
  exact Ne.symm hw

theorem regla (h : D ∈ Uno.vivos) (p : Puerto) :
    D.tipo p = if D.famP p = D.famP (D.par p) then .identidad else .campo := by
  have hv := (Uno.forma (mem_filter.mp h).1).1.valida
  by_cases hp : p ∈ D.Puertos
  · cases ht : D.tipo p with
    | identidad => exact (if_pos (v_ident hv hp ht).1.symm).symm
    | campo => exact (if_neg (diferentes h hp ht)).symm
  obtain ⟨he,ht⟩ := v_fuera hv hp
  rw [he,ht,if_pos rfl]

structure Datos (D : Diagrama) : Prop where
  vivo : D ∈ Uno.vivos
  uno : UnSitio.Forma D
  nudos : D.m = 1
  tres : D.puertos 0 = 3
  sitioTres : (D.dirs 0).card = 3

theorem datos (h : D ∈ Uno.vivos) (hm : D.m ≠ 0) : Datos D := by
  have hu := (Uno.forma (mem_filter.mp h).1).1
  rcases UnSitio.formas hu with ⟨he,_⟩|⟨he,_,hd,hp⟩
  · contradiction
  exact ⟨h,hu,he,hp,hd⟩

def lee (D : Diagrama) (i : Fin 3) := D.famP (D.par (K i))

theorem toma (h : Datos D) (i : Fin 3) : K i ∈ D.Puertos := by
  rw [K,nudo_mem,h.nudos,h.tres]
  exact ⟨Nat.zero_lt_one,i.isLt⟩

/-- Un par entre puertos de nudo sería una identidad prohibida
o un enlace de campo diagonal. Todos terminan en el sitio. -/
theorem cruza (h : Datos D) (i : Fin 3) : D.par (K i) = S (lee D) i := by
  have hp := toma h i
  have hq := (v_par h.uno.valida hp).1
  have hn := UnSitio.sinMarca h.uno hq
  cases he : D.par (K i) with
  | marca => contradiction
  | sitio j B =>
    rw [he] at hq
    have hj := ((sitio_mem _ _ _).mp hq).1
    rw [h.uno.uno] at hj
    rw [Nat.lt_one_iff.mp hj,S,lee,he]
    rfl
  | nudo k t =>
    rw [he] at hq
    have hk := ((nudo_mem _ _ _).mp hq).1
    rw [h.nudos] at hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    cases ht : D.tipo (K i) with
    | identidad =>
      have hx := (v_ident h.uno.valida hp ht).2
      rw [he] at hx
      exact (hx ⟨rfl,rfl⟩).elim
    | campo =>
      have hx := diferentes h.vivo hp ht
      rw [he] at hx
      exact (hx rfl).elim

theorem vuelve (h : Datos D) (i : Fin 3) : D.par (S (lee D) i) = K i := by
  rw [← cruza h]
  exact (v_par h.uno.valida (toma h i)).2.1

theorem inyeccion (h : Datos D) : Function.Injective (lee D) := by
  intro i j he
  have he' : S (lee D) i = S (lee D) j := congrArg (Puerto.sitio 0) he
  have hx := congrArg D.par he'
  rw [vuelve h,vuelve h] at hx
  exact Fin.ext (Puerto.nudo.inj hx).2

theorem familias (h : Datos D) : univ.image (lee D) = D.dirs 0 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    have hx := (v_par h.uno.valida (toma h i)).1
    rw [cruza h] at hx
    exact ((sitio_mem _ _ _).mp hx).2
  rw [h.sitioTres,card_image_of_injective _ (inyeccion h),card_univ,Fintype.card_fin]

theorem obligada (h : Datos D) : bueno (D.fam 0) (lee D) := by
  have hq := h.uno.uno
  have hn : ¬ UnSitio.libre D 0 := by
    intro hn
    have hz := (Uno.forma (mem_filter.mp h.vivo).1).2.1
    rw [UnSitio.cuentaLibres,card_eq_zero] at hz
    have ht : 0 ∈ (range D.m).filter (UnSitio.libre D) :=
      mem_filter.mpr ⟨mem_range.mpr (by rw [h.nudos]; decide),hn⟩
    rw [hz] at ht
    exact not_mem_empty _ ht
  unfold UnSitio.libre at hn
  obtain ⟨j,B,t,hj,hB,ht,he⟩ := Classical.not_not.mp hn
  have hb := (v_ident h.uno.valida ((sitio_mem _ j B).mpr ⟨hj,hB⟩) ht).1
  rw [he] at hb
  change D.fam 0 = B at hb
  rw [show j = 0 by omega,← familias h,← hb] at hB
  obtain ⟨i,_,hi⟩ := mem_image.mp hB
  exact ⟨inyeccion h,i,hi⟩

theorem recupera (h : Datos D) : D = red (D.fam 0) (lee D) := by
  let E := red (D.fam 0) (lee D)
  have hv := h.uno.valida
  have hq : D.q = E.q := h.uno.uno
  have hm : D.m = E.m := h.nudos
  have hn : D.marca = E.marca := h.uno.vacio
  have hd : D.dirs = E.dirs := by
    funext i
    by_cases hi : i = 0
    · subst i; exact (familias h).symm
    rw [v_dirs hv (i:=i) (by rw [h.uno.uno]; omega)]
    simp [E,red,hi]
  have hf : D.fam = E.fam := by
    funext k
    by_cases hk : k = 0
    · subst k; rfl
    rw [(v_norm hv (κ:=k) (by rw [h.nudos]; omega)).2]
    simp [E,red,hk]
  have hp : D.puertos = E.puertos := by
    funext k
    by_cases hk : k = 0
    · subst k; exact h.tres
    rw [(v_norm hv (κ:=k) (by rw [h.nudos]; omega)).1]
    simp [E,red,hk]
  have he : D.Puertos = E.Puertos := by
    simp only [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
      Diagrama.puertosMarca,hq,hd,hm,hp,hn]
  have hr : D.par = E.par := by
    funext p
    by_cases ht : p ∈ E.Puertos
    · obtain ⟨i,rfl|rfl⟩ := cubre ht
      · exact (cruza h i).trans (ida _ _ _).symm
      exact (vuelve h i).trans (vuelta _ (inyeccion h) _).symm
    exact (v_fuera hv (p:=p) (by rw [he]; exact ht)).1.trans (fuera ht).symm
  have hl : D.famP = E.famP := by
    funext p
    cases p <;> simp only [Diagrama.famP,hf,hn]
  refine Diagrama.ext hq hd hm hf hp hn hr ?_
  funext p
  rw [regla h.vivo,hr,hl]
  exact (clase _ _ p).symm

def arma (x : Codigo) := red x.1 (tabla x)
def descifra (D : Diagrama) := guarda (D.fam 0) (lee D)

theorem lectura (F : Fam) (g : Fin 3 → Fam) : lee (red F g) = g := by
  funext i
  rw [lee,ida]
  rfl

theorem inversa (x : Codigo) : descifra (arma x) = x := by
  rw [descifra,arma,lectura]
  rfl

theorem unica : Function.Injective arma :=
  fun x y h => (inversa x).symm.trans ((congrArg descifra h).trans (inversa y))

def grupo (b : Bool) := Uno.vivos.filter fun D => D.m ≠ 0 ∧ (b = true ↔ Uno.hay D)

theorem pertenece (b : Bool) (x : Codigo) :
    x ∈ codigos b ↔ bueno x.1 (tabla x) ∧ (b = true ↔ axial x.1 (tabla x)) := by
  cases b <;> simp [codigos]

theorem realiza (b : Bool) : (codigos b).image arma = grupo b := by
  ext D
  constructor
  · intro hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hc,hb⟩ := (pertenece b x).mp hx
    exact mem_filter.mpr ⟨catalogo hc,Nat.one_ne_zero,hb.trans (detecta _ hc.1).symm⟩
  intro hd
  obtain ⟨hv,hm,hb⟩ := mem_filter.mp hd
  have h := datos hv hm
  refine mem_image.mpr ⟨descifra D,?_,?_⟩
  · rw [pertenece,descifra,carga]
    refine ⟨obligada h,hb.trans ?_⟩
    exact (show Uno.hay D ↔ Uno.hay (red (D.fam 0) (lee D)) by
      exact iff_of_eq (congrArg Uno.hay (recupera h))).trans (detecta _ (inyeccion h))
  rw [arma,descifra,carga]
  exact (recupera h).symm

theorem cardinal (b : Bool) : (grupo b).card = (codigos b).card := by
  rw [← realiza,card_image_of_injective _ unica]

theorem conEje : (Uno.conEje.filter fun D => D.m ≠ 0).card = 24 := by
  have he : (Uno.conEje.filter fun D => D.m ≠ 0) = grupo true := by
    ext D
    simp [Uno.conEje,grupo,and_assoc,and_left_comm,and_comm]
  rw [he,cardinal,con]

theorem sinEje : (Uno.sinEje.filter fun D => D.m ≠ 0).card = 48 := by
  have he : (Uno.sinEje.filter fun D => D.m ≠ 0) = grupo false := by
    ext D
    simp [Uno.sinEje,grupo,and_assoc,and_left_comm,and_comm]
  rw [he,cardinal,sin]

end
end ReinasRealiza.Ancla
