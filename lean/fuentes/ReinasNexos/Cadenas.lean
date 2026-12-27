import ReinasEmpareja

/-! Dos inserciones cuadráticas en grado auxiliar uno. La vuelta por
un solo nudo no agota el sector sin marca. Pueden abrirse dos enlaces
distintos entre los mismos dos nudos. -/
namespace ReinasNexos.Cadenas
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia
open ReinasEmpareja ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2200

variable {D : Diagrama} {T : Tablero} {X : Campos T} {E : Etiquetas X}
    {p r : Puerto}

def Retorno (A : Ficha D) : Prop :=
  ∃ p ∈ enlaces D, longitud (A.cadena p) = 2 ∧ tramos (A.cadena p) = ∅ ∧
    (∀ r ∈ enlaces D, r ≠ p → longitud (A.cadena r) = 0) ∧
    ∃ k t u, p = .nudo k t ∧ D.par p = .nudo k u

def Cruza (D : Diagrama) (p : Puerto) : Prop :=
  ∃ k l t u, p = .nudo k t ∧ D.par p = .nudo l u ∧ k ≠ l ∧ k < D.m ∧ l < D.m

def Paralelas (A : Ficha D) : Prop :=
  D.marca = none ∧ D.m = 2 ∧ D.k = 3 ∧ (∀ k < D.m, D.puertos k = 3) ∧
  (∀ p ∈ enlaces D, Cruza D p) ∧
  ∃ p ∈ enlaces D, ∃ r ∈ enlaces D, r ≠ p ∧
    longitud (A.cadena p) = 1 ∧ longitud (A.cadena r) = 1 ∧
    tramos (A.cadena p) = ∅ ∧ tramos (A.cadena r) = ∅ ∧
    ∀ t ∈ enlaces D, t ≠ p → t ≠ r → longitud (A.cadena t) = 0

/-- El presupuesto permite una sola identidad terminal independiente
cuando todos los demás enlaces aportan al menos un campo. -/
theorem retorna (A : Ficha D) (hv : D.Valido) (hc : D.Conexo) (hq : D.q = 0)
    (hg : gradoAuxiliar A = 1) (hp : p ∈ enlaces D) (hl : 0 < longitud (A.cadena p))
    (hP : D.k + (tramos (A.cadena p)).card ≤ paresElementales A + 1) :
    D.coste = 1 ∧ tramos (A.cadena p) = ∅ ∧
      ∃ k t u, p = .nudo k t ∧ D.par p = .nudo k u := by
  obtain ⟨hm,ht,ho⟩ := mem_filter.mp hp
  obtain ⟨hm',hinv,hne,ht'⟩ := v_par hv hm
  have izq : enCampo A p ↔ 0 ∈ tramos (A.cadena p) := by simp [enCampo,ht,ho]
  have der : enCampo A (D.par p) ↔ longitud (A.cadena p) ∈ tramos (A.cadena p) := by
    simp [enCampo,ht',ht,hinv,not_lt.mpr ho.le]
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  have hg' := (gradoSinTruncar A hv).1
  have hb := Marca.conservaIdentidad A
  have he := Vacio.libresLe A hv
  have hj := Marca.costePositivo A hv hc hg
  have hj' : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
  have hz : tramos (A.cadena p) = ∅ := by
    by_contra hn
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have h₀ : 0 ∈ tramos (A.cadena p) := by
      apply izq.mp
      by_contra h
      rcases Marca.extremoFijo A hq hm ht h with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
    have h₁ : longitud (A.cadena p) ∈ tramos (A.cadena p) := by
      apply der.mp
      by_contra h
      rcases Marca.extremoFijo A hq hm' (ht'.trans ht) h with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
    have h₂ := card_le_card (insert_subset h₀ (singleton_subset_iff.mpr h₁))
    rw [card_pair (Ne.symm hl.ne')] at h₂
    omega
  have hi : ¬enCampo A p := by simp [izq,hz]
  have hd : ¬enCampo A (D.par p) := by simp [der,hz]
  rcases Marca.extremoFijo A hq hm ht hi with ⟨h₁,hp₁⟩|⟨h₁,k,t,hp₁,hk,hnk⟩ <;>
    rcases Marca.extremoFijo A hq hm' (ht'.trans ht) hd with ⟨h₂,hp₂⟩|⟨h₂,l,u,hp₂,hl',hnl⟩
  · exact (hne (hp₂.trans hp₁.symm)).elim
  · omega
  · omega
  · have hlk : l = k := by
      by_contra hn
      have hsub : insert l (insert k (libres A)) ⊆ range D.m :=
        insert_subset (mem_range.mpr hl') (insert_subset (mem_range.mpr hk) (filter_subset _ _))
      have hcard := card_le_card hsub
      rw [card_insert_of_not_mem (by simp [hn,hnl] : l ∉ insert k (libres A)),
        card_insert_of_not_mem hnk,card_range] at hcard
      omega
    exact ⟨by omega,hz,k,t,u,hp₁,by rw [hp₂,hlk]⟩

/-- Se corta una de las dos aristas de longitud uno. Si la otra usase
algún campo, la primera leería la diagonal prohibida de H. -/
theorem sinTramos (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo) (hq : D.q = 0)
    (i : (redAbierta X D).indice) (hi : (redAbierta X D).peso i ≠ 0)
    (hg : gradoAuxiliar (fichasRed E D i) = 1) (hp : p ∈ enlaces D)
    (hl : longitud ((fichasRed E D i).cadena p) = 1)
    (hr : paresElementales (fichasRed E D i) + 2 =
      D.k + (tramos ((fichasRed E D i).cadena p)).card +
        (tramos ((fichasRed E D i).cadena r)).card) :
    tramos ((fichasRed E D i).cadena r) = ∅ := by
  by_contra hn
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨_,hz,k,t,u,rfl,he⟩ := retorna _ hv hc hq hg hp (by omega) (by omega)
  exact hi (Vacio.vueltaRed h i k t u hp he hl hz)

theorem otros (hv : D.Valido) (hp : p ∈ enlaces D) (hr : r ∈ enlaces D) (hne : r ≠ p) :
    (p ≠ .marca ∧ D.par p ≠ .marca) ∨ (r ≠ .marca ∧ D.par r ≠ .marca) := by
  obtain ⟨hp,_,ho⟩ := mem_filter.mp hp
  obtain ⟨hr,_,hu⟩ := mem_filter.mp hr
  have h₁ := (v_par hv hp).2.1
  have h₂ := (v_par hv hr).2.1
  have e : r ≠ D.par p := by intro e; rw [e,h₁] at hu; omega
  have f : D.par r ≠ p := by intro f; rw [f] at h₂; exact e h₂.symm
  have g : D.par r ≠ D.par p := fun g => hne (h₂.symm.trans ((congrArg D.par g).trans h₁))
  by_cases h : p = .marca
  · exact Or.inr ⟨fun e' => hne (e'.trans h.symm),fun e' => f (e'.trans h.symm)⟩
  by_cases h' : D.par p = .marca
  · exact Or.inr ⟨fun e' => e (e'.trans h'.symm),fun e' => g (e'.trans h'.symm)⟩
  exact Or.inl ⟨h,h'⟩

theorem cruzaFija (h : Vacio.SinVuelta E) (hv : D.Valido) (hq : D.q = 0)
    (i : (redAbierta X D).indice) (hi : (redAbierta X D).peso i ≠ 0)
    (hp : p ∈ enlaces D) (hl : longitud ((fichasRed E D i).cadena p) = 1)
    (hz : tramos ((fichasRed E D i).cadena p) = ∅)
    (hm : p ≠ .marca ∧ D.par p ≠ .marca) :
    Cruza D p ∧ (libres (fichasRed E D i)).card + 2 ≤ D.m := by
  let A := fichasRed E D i
  obtain ⟨hmem,hcampo,horden⟩ := mem_filter.mp hp
  obtain ⟨hm',hinv,_,ht⟩ := v_par hv hmem
  have h₁ : ¬enCampo A p := by simp [enCampo,horden,A,hz]
  have h₂ : ¬enCampo A (D.par p) := by
    simp [enCampo,hinv,not_lt.mpr horden.le,A,hz]
  rcases Marca.extremoFijo A hq hmem hcampo h₁ with ⟨_,e⟩|⟨_,k,t,hp₁,hk,hnk⟩
  · exact (hm.1 e).elim
  rcases Marca.extremoFijo A hq hm' (ht.trans hcampo) h₂ with ⟨_,e⟩|⟨_,l,u,hp₂,hl',hnl⟩
  · exact (hm.2 e).elim
  have hne : k ≠ l := by
    intro hkl
    subst l
    subst p
    exact hi (Vacio.vueltaRed h i k t u hp hp₂ hl hz)
  refine ⟨⟨k,l,t,u,hp₁,hp₂,hne,hk,hl'⟩,?_⟩
  have hsub : insert k (insert l (libres A)) ⊆ range D.m :=
    insert_subset (mem_range.mpr hk) (insert_subset (mem_range.mpr hl') (filter_subset _ _))
  have hcard := card_le_card hsub
  rw [card_insert_of_not_mem (by simp [hne,hnk] : k ∉ insert l (libres A)),
      card_insert_of_not_mem hnl,card_range] at hcard
  exact hcard

def cargaNudo (D : Diagrama) (k : ℕ) (v : Puerto) : ℕ :=
  (if v.vertice = .nudo k then 1 else 0) + (if (D.par v).vertice = .nudo k then 1 else 0)

theorem deNudo (hq : D.q = 0) (hm : D.marca = none) {v : Puerto}
    (hv : v ∈ D.Puertos) : ∃ k t, v = .nudo k t ∧ k < D.m := by
  cases v with
  | sitio i F => have := ((sitio_mem D i F).mp hv).1; omega
  | marca => simp [marca_mem,hm] at hv
  | nudo k t => exact ⟨k,t,rfl,((nudo_mem D k t).mp hv).1⟩

/-- Al asignar a cada nudo sus extremos, se conservan los dos puertos
de una vuelta. -/
theorem demanda (hv : D.Valido) (hq : D.q = 0) (hm : D.marca = none)
    {k : ℕ} (hk : k < D.m) :
    D.puertos k ≤ ∑ v ∈ enlaces D, cargaNudo D k v := by
  let F := (enlaces D).filter fun v => v.vertice = .nudo k
  let G := (enlaces D).filter fun v => (D.par v).vertice = .nudo k
  have hsub : (range (D.puertos k)).image (Puerto.nudo k) ⊆ F ∪ G.image D.par := by
    intro v hv'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv'
    have hp := (nudo_mem D k t).mpr ⟨hk,mem_range.mp ht⟩
    obtain ⟨hp',hinv,hne,ht'⟩ := v_par hv hp
    have hh : D.tipo (.nudo k t) = .campo := by
      cases h : D.tipo (.nudo k t) with
      | campo => rfl
      | identidad =>
        obtain ⟨l,u,he,_⟩ := deNudo hq hm hp'
        exact ((v_ident hv hp h).2 ⟨rfl,by simp [he,Puerto.esNudo]⟩).elim
    have hno : (Puerto.nudo k t).orden ≠ (D.par (.nudo k t)).orden :=
      fun he => hne (orden_inj he).symm
    rcases Nat.lt_or_gt_of_ne hno with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hh,h⟩,rfl⟩)
    · have hg : D.par (.nudo k t) ∈ G := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp',ht'.trans hh,by rw [hinv]; exact h⟩,?_⟩
        simp [hinv,Puerto.vertice]
      exact mem_union_right _ (mem_image.mpr ⟨_,hg,hinv⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ (fun _ _ h => (Puerto.nudo.inj h).2),card_range] at hle
  have hle' : D.puertos k ≤ F.card + G.card :=
    hle.trans (Nat.add_le_add_left card_image_le _)
  unfold cargaNudo
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  simpa [F,G] using hle'

theorem unaCarga (hc : Cruza D p) (hm : D.m = 2) {k : ℕ} (hk : k < D.m) :
    cargaNudo D k p = 1 := by
  obtain ⟨l,r,t,u,he,hp,hne,hl,hr⟩ := hc
  unfold cargaNudo
  rw [hp,he]
  simp only [Puerto.vertice,Vertice.nudo.injEq]
  split_ifs <;> omega

theorem cierraParalelas (hv : D.Valido) (hq : D.q = 0) (hm : D.marca = none)
    (hm' : D.m = 2) (hk : D.k = 3) (hp : p ∈ enlaces D) (hr : r ∈ enlaces D)
    (hne : r ≠ p) (hp' : Cruza D p) (hr' : Cruza D r) :
    (∀ k < D.m, D.puertos k = 3) ∧ (∀ v ∈ enlaces D, Cruza D v) := by
  have hrp : r ∈ (enlaces D).erase p := mem_erase.mpr ⟨hne,hr⟩
  have hs : (((enlaces D).erase p).erase r).card = 1 := by
    rw [card_erase_of_mem hrp,card_erase_of_mem hp,show (enlaces D).card = D.k from rfl,hk]
  obtain ⟨v,hv'⟩ := card_eq_one.mp hs
  have hv'' : v ∈ ((enlaces D).erase p).erase r := by rw [hv']; simp
  have hvp := mem_of_mem_erase (mem_of_mem_erase hv'')
  have h (k : ℕ) (hkl : k < D.m) : D.puertos k ≤ 1 + (1 + cargaNudo D k v) := by
    have he := demanda hv hq hm hkl
    rw [← add_sum_erase _ _ hp,← add_sum_erase _ _ hrp,hv',sum_singleton,
      unaCarga hp' hm' hkl,unaCarga hr' hm' hkl] at he
    exact he
  have hc : Cruza D v := by
    obtain ⟨k,t,he,hk'⟩ := deNudo hq hm (mem_filter.mp hvp).1
    obtain ⟨l,u,hf,hl'⟩ := deNudo hq hm (v_par hv (mem_filter.mp hvp).1).1
    refine ⟨k,l,t,u,he,hf,?_,hk',hl'⟩
    intro hkl
    let a := 1-k
    have ha : a < D.m := by unfold a; omega
    have hz : cargaNudo D a v = 0 := by
      unfold cargaNudo
      rw [hf,he]
      simp [Puerto.vertice,show k ≠ a by unfold a; omega,show l ≠ a by unfold a; omega]
    have := h a ha
    have := v_puertos hv ha
    omega
  constructor
  · intro k hkl
    have he := h k hkl
    rw [unaCarga hc hm' hkl] at he
    exact le_antisymm he (v_puertos hv hkl)
  · intro a ha
    by_cases h₁ : a = p
    · exact h₁.symm ▸ hp'
    by_cases h₂ : a = r
    · exact h₂.symm ▸ hr'
    have hmem : a ∈ ((enlaces D).erase p).erase r :=
      mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,ha⟩⟩
    rw [hv',mem_singleton] at hmem
    exact hmem.symm ▸ hc

theorem dosEnlaces (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo) (hq : D.q = 0)
    (i : (redAbierta X D).indice) (hi : (redAbierta X D).peso i ≠ 0)
    (hg : gradoAuxiliar (fichasRed E D i) = 1)
    (hp : p ∈ enlaces D) (hr : r ∈ enlaces D) (hne : r ≠ p)
    (hl : longitud ((fichasRed E D i).cadena p) = 1)
    (hl' : longitud ((fichasRed E D i).cadena r) = 1)
    (hz : ∀ t ∈ enlaces D, t ≠ p → t ≠ r → longitud ((fichasRed E D i).cadena t) = 0) :
    D.coste = 1 ∧ Paralelas (fichasRed E D i) := by
  let A := fichasRed E D i
  have hrp : r ∈ (enlaces D).erase p := mem_erase.mpr ⟨hne,hr⟩
  have he : paresElementales A + 2 =
      D.k + (tramos (A.cadena p)).card + (tramos (A.cadena r)).card := by
    have hh (t) (ht : t ∈ ((enlaces D).erase p).erase r) : (tramos (A.cadena t)).card = 1 := by
      obtain ⟨hne',ht⟩ := mem_erase.mp ht
      obtain ⟨hne'',ht⟩ := mem_erase.mp ht
      have ht' : longitud (A.cadena t) = 0 := hz t ht hne'' hne'
      simp [tramos,ht']
    unfold paresElementales
    rw [← add_sum_erase _ _ hp,← add_sum_erase _ _ hrp,sum_congr rfl hh,
      sum_const,smul_eq_mul,mul_one,card_erase_of_mem hrp,card_erase_of_mem hp]
    have hh' := card_pos.mpr (show ((enlaces D).erase p).Nonempty from ⟨r,hrp⟩)
    rw [card_erase_of_mem hp] at hh'
    have : (enlaces D).card = D.k := rfl
    omega
  have hrz : tramos (A.cadena r) = ∅ := sinTramos h hv hc hq i hi hg hp hl he
  have hpz : tramos (A.cadena p) = ∅ :=
    sinTramos h hv hc hq i hi hg hr hl' (by rw [he]; exact Nat.add_right_comm _ _ _)
  have hh : (libres A).card + 2 ≤ D.m := by
    rcases otros hv hp hr hne with hm|hm
    · exact (cruzaFija h hv hq i hi hp hl hpz hm).2
    · exact (cruzaFija h hv hq i hi hr hl' hrz hm).2
  rw [hpz,hrz,card_empty] at he
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  have hrank := Primera.rangoUno (D:=D) (by omega)
  have hg' := (gradoSinTruncar A hv).1
  have hb := Marca.conservaIdentidad A
  have hj := Marca.costePositivo A hv hc hg
  have hsize := (tamanoFinal D hv hc hj).1
  have hj' : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
  change gradoAuxiliar A = 1 at hg
  have hm : D.m = 2 := by omega
  have hk : D.k = 3 := by omega
  have hmark : D.marca = none := by
    have hx := xb_xd D
    cases e : D.marca with
    | none => rfl
    | some f => simp [e] at hx; omega
  have hno (v) (hv' : v ∈ enlaces D) : v ≠ .marca ∧ D.par v ≠ .marca := by
    have hn (u) (hu : u ∈ D.Puertos) : u ≠ .marca := by
      intro he'
      rw [he'] at hu
      simp [marca_mem,hmark] at hu
    exact ⟨hn v (mem_filter.mp hv').1,hn _ (v_par hv (mem_filter.mp hv').1).1⟩
  obtain ⟨h₁,h₂⟩ := cierraParalelas hv hq hmark hm hk hp hr hne
    (cruzaFija h hv hq i hi hp hl hpz (hno p hp)).1
    (cruzaFija h hv hq i hi hr hl' hrz (hno r hr)).1
  exact ⟨by omega,hmark,hm,hk,h₁,h₂,p,hp,r,hr,hne,hl,hl',hpz,hrz,hz⟩

/-- La clasificación se aplica a los pesos de las claves efectivas,
antes de la suma en (2,1). En el segundo caso la arista no abierta
conecta los dos nudos de los enlaces cuadráticos. -/
theorem clasifica (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (hq : D.q = 0) (i : (redAbierta X D).indice)
    (hg : grados (fichasRed E) D i = (2,1)) (hi : (redAbierta X D).peso i ≠ 0) :
    D.coste = 1 ∧ (Retorno (fichasRed E D i) ∨ Paralelas (fichasRed E D i)) := by
  let A := fichasRed E D i
  have hb : gradoAuxiliar A = 1 := congrArg Prod.snd hg
  have he : D.q + (∑ v ∈ enlaces D, longitud (A.cadena v)) = 2 :=
    (DosSitios.soporta h hv hc i hg hi).1
  have hp : ∃ v ∈ enlaces D, longitud (A.cadena v) ≠ 0 := by
    by_contra! hn
    rw [sum_eq_zero hn] at he
    omega
  obtain ⟨v,hv',hn⟩ := hp
  rw [← add_sum_erase _ _ hv'] at he
  by_cases hlarge : longitud (A.cadena v) = 2
  · have hz : (∑ t ∈ (enlaces D).erase v, longitud (A.cadena t)) = 0 := by omega
    have hlen (t) (ht : t ∈ (enlaces D).erase v) : longitud (A.cadena t) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz t ht
    have hP : D.k + (tramos (A.cadena v)).card ≤ paresElementales A + 1 := by
      have ht (t) (ht : t ∈ (enlaces D).erase v) : (tramos (A.cadena t)).card = 1 := by
        simp [tramos,hlen t ht]
      unfold paresElementales
      rw [← add_sum_erase _ _ hv',sum_congr rfl ht,sum_const,smul_eq_mul,mul_one,
        card_erase_of_mem hv',show (enlaces D).card = D.k from rfl]
      omega
    obtain ⟨hj,hz',hh⟩ := retorna A hv hc hq hb hv' (by omega) hP
    exact ⟨hj,Or.inl ⟨v,hv',hlarge,hz',fun r hr hne =>
      hlen r (mem_erase.mpr ⟨hne,hr⟩),hh⟩⟩
  have hrest : ∃ r ∈ (enlaces D).erase v, longitud (A.cadena r) ≠ 0 := by
    by_contra! hz
    rw [sum_eq_zero hz] at he
    omega
  obtain ⟨r,hr,hr'⟩ := hrest
  rw [← add_sum_erase _ _ hr] at he
  have hz : (∑ t ∈ ((enlaces D).erase v).erase r, longitud (A.cadena t)) = 0 := by omega
  have hlen (t) (ht : t ∈ enlaces D) (htv : t ≠ v) (htr : t ≠ r) :
      longitud (A.cadena t) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz t
      (mem_erase.mpr ⟨htr,mem_erase.mpr ⟨htv,ht⟩⟩)
  have hl₁ : longitud (A.cadena v) = 1 := by omega
  have hl₂ : longitud (A.cadena r) = 1 := by omega
  have hh := dosEnlaces h hv hc hq i hi hb hv' (mem_of_mem_erase hr)
    (mem_erase.mp hr).1 hl₁ hl₂ hlen
  exact ⟨hh.1,Or.inr hh.2⟩

theorem marcada (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (hq : D.q = 0) (hm : D.marca ≠ none) (i : (redAbierta X D).indice)
    (hg : grados (fichasRed E) D i = (2,1)) (hi : (redAbierta X D).peso i ≠ 0) :
    D.coste = 1 ∧ Retorno (fichasRed E D i) := by
  obtain ⟨hj,he|he⟩ := clasifica h hv hc hq i hg hi
  · exact ⟨hj,he⟩
  · exact (hm he.1).elim

section Pesos
open ReinasRecorte ReinasInserta

/-- El selector anula todos los jets residuales y todos los campos.
Su longitud se fija antes de aplicarlo. -/
def minimo (c : Cadena) : ℂ := (0:ℂ)^c.sitios.sum * (0:ℂ)^gCamino c

theorem prolongaMinimo (c : Cadena) (u : ℕ) (b : Bool) :
    minimo (prolonga c u b) = minimo c * (0:ℂ)^u * (0:ℂ)^b.toNat := by
  have he : (prolonga c u b).sitios.sum = c.sitios.sum + u := by simp [ReinasCorrespondencia.prolonga]
  rw [minimo,he,gProlonga,pow_add,pow_add,minimo]
  ring

variable (S : Finset Linea) {B H : MatPaq}

def bajoH (δ : GradosH H) (i j : Linea) :=
  ∑ x ∈ (H i j).claves, (H i j).peso x * (0:ℂ)^(δ i j x)

def bajo (β : TramosB B) (δ : GradosH H) (l : ℕ) (i j : Linea) :=
  ∑ x ∈ (camino S B H l i j).claves,
    (camino S B H l i j).peso x * minimo (leeCamino S β δ l i j x)

theorem inicial (β : TramosB B) (δ : GradosH H) (i j : Linea) :
    bajo S β δ 0 i j = valorB β 0 i j := by
  unfold bajo valorB
  refine sum_congr rfl fun x _ => ?_
  change (B i j).peso x * minimo ⟨[], fun _ => β i j x⟩ = _
  cases he : β i j x <;> simp [minimo,gCamino,longitud]

theorem prolongacion (β : TramosB B) (δ : GradosH H) (l : ℕ) (i j : Linea) :
    bajo S β δ (l+1) i j =
      ∑ k ∈ S, (∑ u ∈ S, bajo S β δ l i u * bajoH δ u k) * valorB β 0 k j := by
  unfold bajo bajoH valorB
  simp only [camino,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  change (camino S B H l i u).peso x * (H u k).peso y * (B k j).peso w *
    minimo (prolonga (leeCamino S β δ l i u x) (δ u k y) (β k j w)) = _
  rw [prolongaMinimo]
  ring

variable {ι : Type} (R C : Finset Linea) (s ρ : ℝ) (N : ℕ) (I : Finset ι)
  (Y : Linea → Linea → ι → ℂ → ℂ)

def indiceH : GradosH (hPaq ρ N I Y) := fun _ _ v => v.1

theorem bajoJets (h : 0 < N) (i j : Linea) :
    bajoH (indiceH ρ N I Y) i j = (ρ:ℂ) * DobleTraza.H I Y i j := by
  simp only [bajoH,hPaq,jetsPaq,indiceH,sum_product]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h)]
  · simp [escalon,jetSig,jetCero,dslope_same,DobleTraza.H,mul_sum]
  · intro k _ hk
    simp [zero_pow hk]

theorem uno (h : 0 < N) {i j : Linea} (hi : i ∈ S) (hj : j ∈ S) :
    bajo S (tramosTorres R C s) (indiceH ρ N I Y) 1 i j =
      (ρ:ℂ) * DobleTraza.H I Y i j := by
  rw [prolongacion]
  simp [inicial,ReinasCorrespondencia.valorTorres,bajoJets ρ N I Y h,ite_mul,mul_ite,hi,hj]

/-- La vuelta de dos inserciones lleva el signo de la arista de
longitud dos. Los extremos ya están orientados por el primer puerto. -/
theorem pesoRetorno (h : 0 < N) {i : Linea} (hi : i ∈ S) :
    (-1:ℂ)^(2-1:ℕ) * bajo S (tramosTorres R C s) (indiceH ρ N I Y) 2 i i =
      -((ρ:ℂ)^2) * ∑ j ∈ S, DobleTraza.H I Y i j * DobleTraza.H I Y j i := by
  rw [prolongacion]
  simp only [ReinasCorrespondencia.valorTorres,zero_mul,sub_zero,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq' S i,if_pos hi,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [uno S R C s ρ N I Y h hi hj,bajoJets ρ N I Y h]
  ring

/-- El selector de términos mínimos coincide con el filtro literal
de la arista abierta, incluido el signo geométrico. -/
theorem enArista (Z : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L a : ℕ) (ha : a < L) (i j : Linea) :
    (∑ x ∈ (arista S Z B H L i j).claves with
      longitud (leeArista S Z β δ L i j x) = a+1,
      (arista S Z B H L i j).peso x * minimo (leeArista S Z β δ L i j x)) =
      (-1:ℂ)^a * bajo S β δ (a+1) i j := by
  rw [sum_filter]
  simp only [longitudArista,arista,unePaq,sum_sigma]
  rw [sum_eq_single_of_mem (a+1) (mem_range.mpr (Nat.succ_lt_succ ha))]
  · change (∑ x ∈ (camino S B H (a+1) i j).claves,
        if a+1 = a+1 then ((-1:ℂ)^a * (camino S B H (a+1) i j).peso x) *
          minimo (leeCamino S β δ (a+1) i j x) else 0) = _
    simp only [bajo,if_true,mul_sum,mul_assoc]
  · intro k _ hk
    simp [hk]

theorem seleccion (c : Cadena) (hl : 0 < longitud c) :
    minimo c = if c.sitios.sum = 0 ∧ tramos c = ∅ then 1 else 0 := by
  have he : gCamino c = (tramos c).card := by simp [gCamino,tramos,hl.ne']
  unfold minimo
  rw [he]
  by_cases h : c.sitios.sum = 0
  · by_cases ht : tramos c = ∅
    · simp [h,ht]
    · simp [h,ht,zero_pow (card_pos.mpr (nonempty_iff_ne_empty.mpr ht)).ne']
  · simp [h,zero_pow h]

/-- Contribución física de una arista con exactamente l sitios,
todos cuadráticos, sin grados residuales y sin campos. -/
def pura (l : ℕ) (i j : Linea) : ℂ :=
  let P := arista S (eTorres R C s) (pTorres R C s) (hPaq ρ N I Y) N i j
  let F := leeArista S (eTorres R C s) (tramosTorres R C s) (indiceH ρ N I Y) N i j
  ∑ x ∈ P.claves with longitud (F x) = l ∧ (F x).sitios.sum = 0 ∧ tramos (F x) = ∅,
    P.peso x

theorem minimoFiltro (a : ℕ) (c : Cadena) (z : ℂ) :
    (if longitud c = a+1 ∧ c.sitios.sum = 0 ∧ tramos c = ∅ then z else 0) =
      if longitud c = a+1 then z * minimo c else 0 := by
  by_cases h : longitud c = a+1
  · simp [h,seleccion c (by omega),mul_ite]
  · simp [h]

theorem pesoPuro (a : ℕ) (ha : a < N) (i j : Linea) :
    pura S R C s ρ N I Y (a+1) i j =
      (-1:ℂ)^a * bajo S (tramosTorres R C s) (indiceH ρ N I Y) (a+1) i j := by
  rw [← enArista S (eTorres R C s) _ _ N a ha]
  dsimp only [pura]
  rw [sum_filter,sum_filter]
  exact sum_congr rfl fun _ _ => minimoFiltro _ _ _

theorem vueltaPura (h : 2 ≤ N) {i : Linea} (hi : i ∈ S) :
    pura S R C s ρ N I Y 2 i i =
      -((ρ:ℂ)^2) * ∑ j ∈ S, DobleTraza.H I Y i j * DobleTraza.H I Y j i := by
  rw [pesoPuro S R C s ρ N I Y 1 h]
  exact pesoRetorno S R C s ρ N I Y (by omega) hi

theorem dosPuras (h : 0 < N) {i j : Linea} (hi : i ∈ S) (hj : j ∈ S) :
    pura S R C s ρ N I Y 1 i j * pura S R C s ρ N I Y 1 i j =
      (ρ:ℂ)^2 * DobleTraza.H I Y i j ^ 2 := by
  rw [pesoPuro S R C s ρ N I Y 0 h, uno S R C s ρ N I Y h hi hj]
  ring

end Pesos

end
end ReinasNexos.Cadenas
