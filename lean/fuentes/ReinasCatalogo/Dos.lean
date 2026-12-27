import ReinasEtiquetas.Siete

/-! Dos sitios sin nudos. Cada diagrama queda determinado por el par
ordenado de familias del campo y el conjunto de identidades directas. -/
namespace ReinasCatalogo.Dos
open Finset ReinasCoste ReinasNexos ReinasEmpareja
open ReinasFisica.Ordinarios
open ReinasEtiquetas.Siete (grupo pertenece)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

abbrev Dato := Fam × Fam × Finset Fam

def bueno (a b : Fam) (S : Finset Fam) : Prop :=
  a ∉ S ∧ b ∉ S ∧ (S.card = 2 ∨ S.card = 3)

def opciones : Finset Dato :=
  univ.filter fun z => bueno z.1 z.2.1 z.2.2

def arma (a b : Fam) (S : Finset Fam) : Diagrama where
  q := 2
  dirs
    | 0 => insert a S
    | 1 => insert b S
    | _ => ∅
  m := 0
  fam _ := .R
  puertos _ := 0
  marca := none
  par
    | .sitio 0 F => if F = a then .sitio 1 b else if F ∈ S then .sitio 1 F else .sitio 0 F
    | .sitio 1 F => if F = b then .sitio 0 a else if F ∈ S then .sitio 0 F else .sitio 1 F
    | p => p
  tipo
    | .sitio 0 F => if F = a then .campo else .identidad
    | .sitio 1 F => if F = b then .campo else .identidad
    | _ => .identidad

def diagrama (z : Dato) := arma z.1 z.2.1 z.2.2

variable {D : Diagrama} {a b F G : Fam} {S : Finset Fam} {p : Puerto}

theorem separa (h : bueno a b S) (hF : F ∈ S) : F ≠ a ∧ F ≠ b :=
  ⟨fun e => h.1 (e ▸ hF),fun e => h.2.1 (e ▸ hF)⟩

theorem puertos (a b : Fam) (S : Finset Fam) (p : Puerto) :
    p ∈ (arma a b S).Puertos ↔
    p = .sitio 0 a ∨ p = .sitio 1 b ∨
    ∃ F ∈ S, p = .sitio 0 F ∨ p = .sitio 1 F := by
  cases p with
  | marca => simp [marca_mem,arma]
  | nudo => simp [nudo_mem,arma]
  | sitio i F =>
    rcases i with _|(_|i)
    · simp [sitio_mem,arma]
    · simp [sitio_mem,arma]
    · simp [sitio_mem,arma]

theorem norm (a b : Fam) (S : Finset Fam) (p : Puerto)
    (hp : p ∉ (arma a b S).Puertos) :
    (arma a b S).par p = p ∧ (arma a b S).tipo p = .identidad := by
  cases p with
  | marca => exact ⟨rfl,rfl⟩
  | nudo => exact ⟨rfl,rfl⟩
  | sitio i F =>
    rcases i with _|(_|i)
    · simp [sitio_mem,arma] at hp
      simp [arma,hp.1,hp.2]
    · simp [sitio_mem,arma] at hp
      simp [arma,hp.1,hp.2]
    · exact ⟨rfl,rfl⟩

theorem valido (h : bueno a b S) : (arma a b S).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,norm a b S,?_⟩
  · intro i hi
    change i < 2 at hi
    have ht := h.2.2
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · change (insert a S).card = 3 ∨ (insert a S).card = 4
      rw [card_insert_of_not_mem h.1]; omega
    · change (insert b S).card = 3 ∨ (insert b S).card = 4
      rw [card_insert_of_not_mem h.2.1]; omega
  · intro i hi
    change 2 ≤ i at hi
    rcases i with _|(_|i) <;> first | omega | rfl
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro F hF
    cases hF
  · intro p hp
    rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩
    · simp [arma,sitio_mem]
    · simp [arma,sitio_mem]
    · simp [arma,sitio_mem,(separa h hF).1,(separa h hF).2,hF]
    · simp [arma,sitio_mem,(separa h hF).1,(separa h hF).2,hF]
  · intro p hp ht
    rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩
    · simp [arma] at ht
    · simp [arma] at ht
    · simp [arma,Diagrama.famP,Puerto.esNudo,(separa h hF).1,hF]
    · simp [arma,Diagrama.famP,Puerto.esNudo,(separa h hF).2,hF]

theorem conexo (a b : Fam) (S : Finset Fam) : (arma a b S).Conexo := by
  have hi := (puertos a b S (.sitio 0 a)).mpr (Or.inl rfl)
  have hj := (puertos a b S (.sitio 1 b)).mpr (.inr (.inl rfl))
  have he (p) (hp : p ∈ (arma a b S).Puertos) :
      p.vertice = .sitio 0 ∨ p.vertice = .sitio 1 := by
    rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩ <;> simp [Puerto.vertice]
  refine ⟨⟨_,hi⟩,?_⟩
  rintro Z hc ⟨p,hp,hz⟩ q hq
  have h : Vertice.sitio 0 ∈ Z ↔ Vertice.sitio 1 ∈ Z := by
    constructor
    · intro t
      simpa [arma,Puerto.vertice] using hc _ hi t
    · intro t
      simpa [arma,Puerto.vertice] using hc _ hj t
  have hz₀ : Vertice.sitio 0 ∈ Z := by
    rcases he p hp with ha|ha <;> rw [ha] at hz
    · exact hz
    · exact h.mpr hz
  rcases he q hq with hb|hb <;> rw [hb]
  · exact hz₀
  · exact h.mp hz₀

theorem antes (a b : Fam) : (Puerto.sitio 0 a).orden < (Puerto.sitio 1 b).orden := by
  cases a <;> cases b <;> decide

theorem campo (h : bueno a b S) : (arma a b S).k = 1 := by
  apply card_eq_one.mpr
  refine ⟨.sitio 0 a,?_⟩
  ext p
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hp,ht,ho⟩
    rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩
    · rfl
    · simp [arma,not_lt.mpr (antes a b).le] at ho
    · simp [arma,(separa h hF).1] at ht
    · simp [arma,(separa h hF).2] at ht
  · rintro rfl
    exact ⟨(puertos ..).mpr (Or.inl rfl),by simp [arma],by simpa [arma] using antes a b⟩

theorem rangoDos (hq : D.q = 2) (hne : F ≠ G) (hf : D.Unido F 0 1) (hg : D.Unido G 0 1) :
    D.rango = 2 := by
  let x : Fin D.q := ⟨0,by omega⟩
  let y : Fin D.q := ⟨1,by omega⟩
  have hn : x ≠ y := by simp [x,y,Fin.ext_iff]
  have hi : LinearIndependent ℝ ![ecu D F x y,ecu D G x y] := by
    rw [LinearIndependent.pair_iff]
    intro s t ht
    have h₀ := congrFun ht (x,0)
    have h₁ := congrFun ht (x,1)
    simp [ecu,hn] at h₀ h₁
    cases F <;> cases G <;> simp [cf] at hne h₀ h₁ <;> constructor <;> linarith
  have hs : Submodule.span ℝ (Set.range ![ecu D F x y,ecu D G x y]) ≤
      Submodule.span ℝ D.Ecu := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨F,x,y,hf,rfl⟩
    · exact Submodule.subset_span ⟨G,x,y,hg,rfl⟩
  have hh := Submodule.finrank_mono hs
  have hc := finrank_span_eq_card hi
  simp only [Fintype.card_fin] at hc
  exact le_antisymm (Nudos.rangoDos hq).1 (hc.ge.trans hh)

theorem rango (h : bueno a b S) : (arma a b S).rango = 2 := by
  have hu (F) (hF : F ∈ S) : (arma a b S).Unido F 0 1 := by
    simp [Diagrama.Unido,arma,hF,(separa h hF).1,(separa h hF).2]
  have ht := h.2.2
  obtain ⟨F,hF,G,hG,hn⟩ := one_lt_card.mp (show 1 < S.card by omega)
  exact rangoDos rfl hn (hu F hF) (hu G hG)

theorem perteneceReal (h : bueno a b S) : arma a b S ∈ grupo .sin := by
  have hf : (arma a b S).f = 0 := by simp [Diagrama.f,arma]
  have hk := campo h
  have hr := rango h
  refine (pertenece .sin).mpr ⟨mem_filter.mpr ⟨?_,rfl,hr⟩,rfl,hf,hk⟩
  apply ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
  refine ⟨valido h,conexo _ _ _,rfl,?_⟩
  have hx : (arma a b S).xb = 0 := by simp [Diagrama.xb,arma]
  simp only [Diagrama.coste,hr,hf,hk,hx,show (arma a b S).q = 2 from rfl]
  norm_num

theorem formaReal (h : D ∈ grupo .sin) : Forma D ∧ D.m = 0 ∧ D.k = 1 := by
  obtain ⟨hd,hm,_,hk⟩ := (pertenece .sin).mp h
  exact ⟨(catalogada hd).1,hm,hk⟩

theorem sitioReal (h : D ∈ grupo .sin) (hp : p ∈ D.Puertos) :
    ∃ i F, i < 2 ∧ F ∈ D.dirs i ∧ p = .sitio i F := by
  obtain ⟨hf,hm,_⟩ := formaReal h
  cases p with
  | marca => simp [marca_mem,hf.marca] at hp
  | nudo => simp [nudo_mem,hm] at hp
  | sitio i F =>
    obtain ⟨hi,hF⟩ := (sitio_mem _ _ _).mp hp
    exact ⟨i,F,hf.sitios ▸ hi,hF,rfl⟩

theorem identidad (h : D ∈ grupo .sin) {i j : ℕ} (hi : i < 2) (hj : j < 2)
    (hn : i ≠ j) (hF : F ∈ D.dirs i) (ht : D.tipo (.sitio i F) = .identidad) :
    F ∈ D.dirs j ∧ D.par (.sitio i F) = .sitio j F ∧ D.tipo (.sitio j F) = .identidad := by
  have hf := (formaReal h).1
  have hp := (sitio_mem D i F).mpr ⟨by rw [hf.sitios]; exact hi,hF⟩
  obtain ⟨hm,_,he,hy⟩ := v_par hf.valida hp
  have hx := (v_ident hf.valida hp ht).1
  obtain ⟨k,G,hk,hG,hp'⟩ := sitioReal h hm
  rw [hp'] at hx he hy
  have hg : G = F := hx
  subst G
  have hki : k ≠ i := fun e => he (by rw [e])
  have hkj : k = j := by omega
  subst k
  exact ⟨hG,hp',hy.trans ht⟩

def camposReales (D : Diagrama) := D.Puertos.filter fun p => D.tipo p = .campo

theorem parReal (h : D ∈ grupo .sin) :
    ∃ p q, p ∈ camposReales D ∧ q ∈ camposReales D ∧ p ≠ q := by
  obtain ⟨hf,_,hk⟩ := formaReal h
  unfold Diagrama.k at hk
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one hk.symm)
  obtain ⟨hp,ht,_⟩ := mem_filter.mp hp
  obtain ⟨hq,_,hn,he⟩ := v_par hf.valida hp
  exact ⟨p,D.par p,mem_filter.mpr ⟨hp,ht⟩,mem_filter.mpr ⟨hq,he.trans ht⟩,Ne.symm hn⟩

/-- Si un sitio sólo tuviera identidades, éstas ocuparían al menos
tres familias en el otro sitio. Los dos extremos de campo forzarían
una quinta familia. -/
theorem hay (h : D ∈ grupo .sin) {i j : ℕ} (hi : i < 2) (hj : j < 2) (hn : i ≠ j) :
    ∃ F, F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .campo := by
  have hf := (formaReal h).1
  by_contra! hx
  have pasa (F) (hF : F ∈ D.dirs i) :
      F ∈ D.dirs j ∧ D.par (.sitio i F) = .sitio j F ∧ D.tipo (.sitio j F) = .identidad := by
    apply identidad h hi hj hn hF
    cases he : D.tipo (.sitio i F) with
    | campo => exact (hx F hF he).elim
    | identidad => rfl
  have lejos (p) (hp : p ∈ camposReales D) :
      ∃ F ∈ D.dirs j, F ∉ D.dirs i ∧ p = Puerto.sitio j F := by
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨k,F,hk,hF,rfl⟩ := sitioReal h hp
    have hki : k ≠ i := by rintro rfl; exact hx F hF ht
    have hkj : k = j := by omega
    subst k
    refine ⟨F,hF,fun ha => ?_,rfl⟩
    rw [(pasa F ha).2.2] at ht
    contradiction
  obtain ⟨p,q,hp,hq,hne⟩ := parReal h
  obtain ⟨A₀,ha,ha',rfl⟩ := lejos p hp
  obtain ⟨B₀,hb,hb',rfl⟩ := lejos q hq
  have hab : A₀ ≠ B₀ := fun e => hne (by rw [e])
  have hs : insert A₀ (insert B₀ (D.dirs i)) ⊆ D.dirs j :=
    insert_subset ha (insert_subset hb (fun F hF => (pasa F hF).1))
  have hc := card_le_card hs
  rw [card_insert_of_not_mem (by simp [hab,ha']),card_insert_of_not_mem hb'] at hc
  have h₁ := v_card hf.valida (i:=i) (by rw [hf.sitios]; exact hi)
  have h₂ := v_card hf.valida (i:=j) (by rw [hf.sitios]; exact hj)
  omega

theorem recupera (h : D ∈ grupo .sin) :
    ∃ a b S, bueno a b S ∧ D = arma a b S := by
  obtain ⟨a,ha,hta⟩ := hay h (i:=0) (j:=1) (by decide) (by decide) (by decide)
  obtain ⟨b,hb,htb⟩ := hay h (i:=1) (j:=0) (by decide) (by decide) (by decide)
  obtain ⟨hf,hm,hk⟩ := formaReal h
  have ha' := (sitio_mem D 0 a).mpr ⟨by rw [hf.sitios]; decide,ha⟩
  have hb' := (sitio_mem D 1 b).mpr ⟨by rw [hf.sitios]; decide,hb⟩
  have he : ({Puerto.sitio 0 a,Puerto.sitio 1 b} : Finset Puerto) = camposReales D := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset (mem_filter.mpr ⟨ha',hta⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb',htb⟩))
    · have hi : (camposReales D).card ≤ 2*D.k := fn_campo hf.valida
      simpa [hk] using hi
  have hpa : D.par (.sitio 0 a) = .sitio 1 b := by
    obtain ⟨ha,_,hne,hy⟩ := v_par hf.valida ha'
    have hx : D.par (.sitio 0 a) ∈ camposReales D := mem_filter.mpr ⟨ha,hy.trans hta⟩
    rw [← he,mem_insert,mem_singleton] at hx
    exact hx.resolve_left hne
  have hpb : D.par (.sitio 1 b) = .sitio 0 a := by
    rw [← hpa]
    exact (v_par hf.valida ha').2.1
  have hi (F) (hp : Puerto.sitio 0 F ∈ D.Puertos) (hne : F ≠ a) :
      D.tipo (.sitio 0 F) = .identidad := by
    cases ht : D.tipo (.sitio 0 F) with
    | identidad => rfl
    | campo =>
      have hx : Puerto.sitio 0 F ∈ camposReales D := mem_filter.mpr ⟨hp,ht⟩
      simp [← he,hne] at hx
  have hj (F) (hp : Puerto.sitio 1 F ∈ D.Puertos) (hne : F ≠ b) :
      D.tipo (.sitio 1 F) = .identidad := by
    cases ht : D.tipo (.sitio 1 F) with
    | identidad => rfl
    | campo =>
      have hx : Puerto.sitio 1 F ∈ camposReales D := mem_filter.mpr ⟨hp,ht⟩
      simp [← he,hne] at hx
  let S := (D.dirs 0).erase a
  have s₀ : a ∉ S := not_mem_erase _ _
  have hs (F) (hF : F ∈ S) :
      F ∈ D.dirs 1 ∧ D.par (.sitio 0 F) = .sitio 1 F ∧ D.tipo (.sitio 1 F) = .identidad := by
    obtain ⟨hne,hF⟩ := mem_erase.mp hF
    exact identidad h (i:=0) (j:=1) (by decide) (by decide) (by decide) hF
      (hi _ ((sitio_mem _ _ _).mpr ⟨by rw [hf.sitios]; decide,hF⟩) hne)
  have s₁ : b ∉ S := fun e => by have := (hs _ e).2.2; rw [htb] at this; contradiction
  have s₂ : D.dirs 0 = insert a S := (insert_erase ha).symm
  have s₃ : D.dirs 1 = insert b S := by
    refine Subset.antisymm ?_ (insert_subset hb fun F hF => (hs F hF).1)
    intro F hF
    by_cases hne : F = b
    · exact mem_insert.mpr (Or.inl hne)
    have hx := hj F ((sitio_mem _ _ _).mpr ⟨by rw [hf.sitios]; decide,hF⟩) hne
    obtain ⟨hu,_,ht⟩ := identidad h (i:=1) (j:=0) (by decide) (by decide) (by decide) hF hx
    have hna : F ≠ a := by rintro rfl; rw [hta] at ht; contradiction
    exact mem_insert_of_mem (mem_erase.mpr ⟨hna,hu⟩)
  have hg : bueno a b S := by
    refine ⟨s₀,s₁,?_⟩
    have ht := v_card hf.valida (i:=0) (by rw [hf.sitios]; decide)
    rw [s₂,card_insert_of_not_mem s₀] at ht
    omega
  have hd : D.dirs = (arma a b S).dirs := by
    funext i
    rcases i with _|(_|i)
    · exact s₂
    · exact s₃
    · exact v_dirs hf.valida (by rw [hf.sitios]; omega)
  have heq (p) : D.par p = (arma a b S).par p ∧ D.tipo p = (arma a b S).tipo p := by
    by_cases hp : p ∈ (arma a b S).Puertos
    · rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩
      · simp [arma,hpa,hta]
      · simp [arma,hpb,htb]
      · have hm := (sitio_mem D 0 F).mpr ⟨by rw [hf.sitios]; decide,(mem_erase.mp hF).2⟩
        simp [arma,(hs _ hF).2.1,hi _ hm (separa hg hF).1,(separa hg hF).1,hF]
      · have hm := (sitio_mem D 0 F).mpr ⟨by rw [hf.sitios]; decide,(mem_erase.mp hF).2⟩
        have hx := (v_par hf.valida hm).2.1
        rw [(hs _ hF).2.1] at hx
        simp [arma,hx,(hs _ hF).2.2,(separa hg hF).2,hF]
    have hx : p ∉ D.Puertos := by
      intro hx
      obtain ⟨i,F,hi,hF,rfl⟩ := sitioReal h hx
      rw [hd] at hF
      exact hp ((sitio_mem _ _ _).mpr ⟨hi,hF⟩)
    obtain ⟨h₁,h₂⟩ := v_fuera hf.valida hx
    obtain ⟨h₃,h₄⟩ := norm a b S p hp
    exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩
  refine ⟨a,b,S,hg,Diagrama.ext hf.sitios hd hm ?_ ?_ hf.marca
    (funext fun p => (heq p).1) (funext fun p => (heq p).2)⟩
  · exact funext fun i => (v_norm hf.valida (κ:=i) (by omega)).2
  · exact funext fun i => (v_norm hf.valida (κ:=i) (by omega)).1

theorem enOpciones (a b : Fam) (S : Finset Fam) :
    (a,b,S) ∈ opciones ↔ bueno a b S := by simp [opciones]

theorem inyectiva : Set.InjOn diagrama (↑opciones) := by
  rintro ⟨a,b,S⟩ ha ⟨c,d,T⟩ hb he
  change arma a b S = arma c d T at he
  have hc : a = c := by
    by_contra hn
    have hx := congrArg (fun D : Diagrama => D.tipo (.sitio 0 a)) he
    simp [arma,hn] at hx
  have hd : b = d := by
    by_contra hn
    have hx := congrArg (fun D : Diagrama => D.tipo (.sitio 1 b)) he
    simp [arma,hn] at hx
  subst c d
  have hs : insert a S = insert a T := congrArg (fun D : Diagrama => D.dirs 0) he
  have hx := congrArg (fun M : Finset Fam => M.erase a) hs
  dsimp only at hx
  rw [erase_insert ((enOpciones ..).mp ha).1,erase_insert ((enOpciones ..).mp hb).1] at hx
  rw [hx]

theorem biyeccion : Set.BijOn diagrama (↑opciones) (↑(grupo .sin)) := by
  refine ⟨?_,inyectiva,?_⟩
  · rintro ⟨a,b,S⟩ h
    exact perteneceReal ((enOpciones ..).mp h)
  · intro D h
    obtain ⟨a,b,S,hg,rfl⟩ := recupera h
    exact ⟨(a,b,S),(enOpciones ..).mpr hg,rfl⟩

theorem primeros (h : bueno a b S) :
    (arma a b S).primeros = insert (.sitio 0 a) (S.image (Puerto.sitio 0)) := by
  ext p
  rw [Diagrama.primeros,mem_filter,mem_insert]
  constructor
  · rintro ⟨hp,ho⟩
    rcases (puertos a b S p).mp hp with rfl|rfl|⟨F,hF,rfl|rfl⟩
    · exact Or.inl rfl
    · simp [arma,not_lt.mpr (antes a b).le] at ho
    · exact Or.inr (mem_image_of_mem _ hF)
    · simp [arma,not_lt.mpr (antes F F).le,(separa h hF).2,hF] at ho
  · rintro (rfl|hp)
    · exact ⟨(puertos ..).mpr (Or.inl rfl),by simpa [arma] using antes a b⟩
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
    exact ⟨(puertos ..).mpr (.inr (.inr ⟨F,hF,.inl rfl⟩)),
      by simpa [arma,(separa h hF).1,hF] using antes F F⟩

def nucleo (a b : Fam) : ℂ := par (natural a) (natural b)

def valor (z : Dato) : ℂ := nucleo z.1 z.2.1 * (-1)^z.2.2.card

theorem peso (h : bueno a b S) : contraccion (arma a b S) = valor (a,b,S) := by
  have hn : Puerto.sitio 0 a ∉ S.image (Puerto.sitio 0) := by simp [h.1]
  have hi : Function.Injective (Puerto.sitio 0) := fun _ _ e => (Puerto.sitio.inj e).2
  have hp : arco (arma a b S) (.sitio 0 a) = nucleo a b := by
    simp [nucleo,arco,signo,Puerto.esNudo,Diagrama.famP,arma]
  have hm (F) (hF : F ∈ S) : arco (arma a b S) (.sitio 0 F) = -1 := by
    simp [arco,signo,Puerto.esNudo,arma,(separa h hF).1,hF]
  rw [contraccion,primeros h,prod_insert hn,hp,prod_image hi.injOn,prod_congr rfl hm,prod_const]
  rfl

theorem modelo : ReinasEtiquetas.Siete.importe .sin = 1/2 * ∑ z ∈ opciones, valor z := by
  rw [ReinasEtiquetas.Siete.interior,ReinasEtiquetas.Siete.factor]
  congr 1
  symm
  refine sum_bij (fun z _ => diagrama z) (fun _ h => biyeccion.1 h)
    (fun _ h _ g => inyectiva h g) (fun _ h => by
      obtain ⟨z,hz,he⟩ := biyeccion.2.2 h
      exact ⟨z,hz,he⟩) ?_
  rintro ⟨a,b,S⟩ h
  exact (peso ((enOpciones ..).mp h)).symm

/-- Las identidades directas usan un subconjunto de dos o tres
familias entre las que no ocupan los extremos del campo. -/
def restantes (a b : Fam) := ((univ : Finset Fam).erase a).erase b

theorem elecciones (a b : Fam) :
    univ.filter (bueno a b) =
      (restantes a b).powersetCard 2 ∪ (restantes a b).powersetCard 3 := by
  ext S
  have hs : S ⊆ restantes a b ↔ a ∉ S ∧ b ∉ S := by
    constructor
    · intro h
      exact ⟨fun ha => (mem_erase.mp (mem_erase.mp (h ha)).2).1 rfl,
        fun hb => (mem_erase.mp (h hb)).1 rfl⟩
    · rintro ⟨ha,hb⟩ F hF
      exact mem_erase.mpr ⟨fun e => hb (e ▸ hF),
        mem_erase.mpr ⟨fun e => ha (e ▸ hF),mem_univ _⟩⟩
  simp only [mem_filter,mem_univ,true_and,bueno,mem_union,mem_powersetCard,hs]
  tauto

theorem sumaPorTamano (T : Finset Fam) (m : ℕ) (w : ℂ) :
    (∑ S ∈ T.powersetCard m, w * (-1)^S.card) =
      (T.card.choose m : ℂ) * (w * (-1)^m) := by
  rw [sum_congr rfl (show ∀ S ∈ T.powersetCard m, w * (-1)^S.card = w * (-1)^m from
    fun _ h => by rw [(mem_powersetCard.mp h).2]),sum_const,nsmul_eq_mul,card_powersetCard]

theorem cuatroFamilias : (univ : Finset Fam) = {.R,.C,.D,.A} := by
  ext F
  cases F <;> simp

theorem porExtremos (a b : Fam) :
    (∑ S, if bueno a b S then nucleo a b * (-1)^S.card else 0) =
      (if a = b then 2 else 1) * nucleo a b := by
  have hu : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
  rw [← sum_filter,elecciones,sum_union ((restantes a b).pairwise_disjoint_powersetCard
    (by decide : 2 ≠ 3)),sumaPorTamano,sumaPorTamano]
  by_cases h : a = b
  · subst b
    have hc : (restantes a a).card = 3 := by
      rw [restantes,erase_idem,card_erase_of_mem (mem_univ _),hu]
    rw [hc,if_pos rfl,show Nat.choose 3 2 = 3 by decide,show Nat.choose 3 3 = 1 by decide]
    push_cast
    ring
  have hc : (restantes a b).card = 2 := by
    rw [restantes,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),hu]
  rw [hc,if_neg h,show Nat.choose 2 2 = 1 by decide,show Nat.choose 2 3 = 0 by decide]
  push_cast
  ring

theorem sumaFam (f : Fam → ℂ) :
    (∑ F, f F) = f .R + (f .C + (f .D + f .A)) := by
  rw [cuatroFamilias,
    sum_insert (by decide : Fam.R ∉ ({Fam.C,Fam.D,Fam.A} : Finset Fam)),
    sum_insert (by decide : Fam.C ∉ ({Fam.D,Fam.A} : Finset Fam)),
    sum_insert (by decide : Fam.D ∉ ({Fam.A} : Finset Fam)),sum_singleton]

theorem dosEjes :
    (∑ z ∈ opciones, valor z) = 5/2 := by
  simp only [opciones,sum_filter,Fintype.sum_prod_type,valor,porExtremos]
  simp only [sumaFam]
  simp [nucleo,par,natural,
    show Fam.R ≠ Fam.C by decide,
    show Fam.R ≠ Fam.D by decide,
    show Fam.R ≠ Fam.A by decide,
    show Fam.C ≠ Fam.R by decide,
    show Fam.C ≠ Fam.D by decide,
    show Fam.C ≠ Fam.A by decide,
    show Fam.D ≠ Fam.R by decide,
    show Fam.D ≠ Fam.C by decide,
    show Fam.D ≠ Fam.A by decide,
    show Fam.A ≠ Fam.R by decide,
    show Fam.A ≠ Fam.C by decide,
    show Fam.A ≠ Fam.D by decide,
    show true ≠ false by decide,show false ≠ true by decide]
  norm_num

theorem importe : ReinasEtiquetas.Siete.importe .sin = 5/4 := by
  rw [modelo,dosEjes]
  norm_num


end
end ReinasCatalogo.Dos

