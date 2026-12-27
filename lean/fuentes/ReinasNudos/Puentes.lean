import ReinasCatalogo

/-! Dos sitios y un nudo cúbico con una sola identidad.
Las elecciones son la familia del nudo, el sitio que lo toca y el
puerto numerado que lleva la identidad. -/
namespace ReinasNudos.Puentes
open Finset ReinasCoste ReinasNexos ReinasEmpareja
open ReinasFisica.Ordinarios
open ReinasEtiquetas.Siete (grupo pertenece identidades extremos puntas
  enBoca total enExtremos cuentaUno)
open ReinasCatalogo.Dos (antes rangoDos cuatroFamilias sumaFam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 2000

variable {D : Diagrama} {a F : Fam} {i j t u : ℕ} {p : Puerto}

/-- El tercer puerto del nudo, excluidos el fijo y el dado. -/
def otro (t u : ℕ) := 3 - (t + u)

theorem tercero (ht : t < 3) (hu : u < 3) (hn : u ≠ t) :
    otro t u < 3 ∧ otro t u ≠ t ∧ otro t u ≠ u ∧ otro t (otro t u) = u := by
  unfold otro
  omega

def libres (a : Fam) := (univ : Finset Fam).erase a

theorem tres (a : Fam) : (libres a).card = 3 := by
  have hc : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
  rw [libres,card_erase_of_mem (mem_univ _),hc]

theorem enLibres : F ∈ libres a ↔ F ≠ a := by simp [libres]

def arma (a : Fam) (i t : ℕ) : Diagrama where
  q := 2
  dirs j := if j < 2 then if j = i then univ else libres a else ∅
  m := 1
  fam k := if k = 0 then a else .R
  puertos k := if k = 0 then 3 else 0
  marca := none
  par
    | .sitio j F =>
      if j < 2 then
        if F = a then
          if j = i then .nudo 0 t else .sitio j F
        else .sitio (1-j) F
      else .sitio j F
    | .nudo k u =>
      if k = 0 ∧ u < 3 then
        if u = t then .sitio i a else .nudo 0 (otro t u)
      else .nudo k u
    | .marca => .marca
  tipo
    | .nudo k u => if k = 0 ∧ u < 3 ∧ u ≠ t then .campo else .identidad
    | _ => .identidad

theorem sitio (hi : i < 2) (t : ℕ) (a : Fam) :
    Puerto.sitio i a ∈ (arma a i t).Puertos := by simp [sitio_mem,arma,hi]

theorem directo (hj : j < 2) (hn : F ≠ a) (i t : ℕ) :
    Puerto.sitio j F ∈ (arma a i t).Puertos := by
  rw [sitio_mem]
  refine ⟨hj,?_⟩
  by_cases he : j = i
  · subst j; simp [arma,hj]
  simp [arma,hj,he,enLibres,hn]

theorem nudo (hu : u < 3) (a : Fam) (i t : ℕ) :
    Puerto.nudo 0 u ∈ (arma a i t).Puertos := by simp [nudo_mem,arma,hu]

theorem puertos (hp : p ∈ (arma a i t).Puertos) :
    p = .sitio i a ∨ (∃ j < 2, ∃ F ≠ a, p = .sitio j F) ∨
      p = .nudo 0 t ∨ ∃ u < 3, u ≠ t ∧ p = .nudo 0 u := by
  cases p with
  | marca => simp [marca_mem,arma] at hp
  | sitio j F =>
    obtain ⟨hj,hF⟩ := (sitio_mem _ _ _).mp hp
    change j < 2 at hj
    by_cases hn : F = a
    · subst F
      by_cases he : j = i
      · rw [he]; exact Or.inl rfl
      · simp [arma,hj,he,enLibres] at hF
    exact .inr (.inl ⟨j,hj,F,hn,rfl⟩)
  | nudo k u =>
    obtain ⟨hk,hu⟩ := (nudo_mem _ _ _).mp hp
    change k < 1 at hk
    have : k = 0 := by omega
    subst k
    by_cases he : u = t
    · exact .inr (.inr (.inl (by rw [he])))
    exact .inr (.inr (.inr ⟨u,hu,he,rfl⟩))

theorem fuera (hp : p ∉ (arma a i t).Puertos) :
    (arma a i t).par p = p ∧ (arma a i t).tipo p = .identidad := by
  cases p with
  | marca => exact ⟨rfl,rfl⟩
  | sitio j F =>
    by_cases hj : j < 2
    · by_cases hn : F = a
      · subst F
        have he : j ≠ i := by rintro rfl; exact hp (sitio hj t a)
        simp [arma,hj,he]
      exact (hp (directo hj hn _ _)).elim
    simp [arma,hj]
  | nudo k u =>
    by_cases hk : k = 0
    · subst k
      have hu : ¬u < 3 := fun h => hp (nudo h _ _ _)
      simp [arma,hu]
    simp [arma,hk]

theorem valido (a : Fam) (hi : i < 2) (ht : t < 3) : (arma a i t).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ => fuera,?_⟩
  · intro j hj
    change j < 2 at hj
    have hc : (univ : Finset Fam).card = 4 := by rw [cuatroFamilias]; decide
    by_cases he : j = i <;> simp [arma,hj,hi,he,tres,hc]
  · intro j hj
    change 2 ≤ j at hj
    simp [arma,not_lt.mpr hj]
  · intro k hk
    change k < 1 at hk
    have : k = 0 := by omega
    subst k
    exact le_rfl
  · intro k hk
    change 1 ≤ k at hk
    simp [arma,show k ≠ 0 by omega]
  · intro F hF
    cases hF
  · intro p hp
    rcases puertos hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
    · refine ⟨?_,?_⟩
      · simpa [arma,hi] using nudo ht a i t
      simp [arma,hi,ht]
    · have h₁ : 1-j < 2 := by omega
      have h₂ : 1-j ≠ j := by omega
      have h₃ : 1-(1-j) = j := by omega
      refine ⟨?_,?_⟩
      · simpa [arma,hj,hn] using directo h₁ hn i t
      simp [arma,hj,hn,h₁,h₂,h₃]
    · refine ⟨?_,?_⟩
      · simpa [arma,ht] using sitio hi t a
      simp [arma,hi,ht]
    · obtain ⟨hx,hy,hz,hw⟩ := tercero ht hu hn
      refine ⟨?_,?_⟩
      · simpa [arma,hu,hn] using nudo hx a i t
      simp [arma,hu,hn,hx,hy,hz,hw]
  · intro p hp h
    rcases puertos hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
    · simp [arma,hi,Diagrama.famP,Puerto.esNudo]
    · simp [arma,hj,hn,Diagrama.famP,Puerto.esNudo]
    · simp [arma,ht,Diagrama.famP,Puerto.esNudo]
    · simp [arma,hu,hn] at h

theorem conexo (a : Fam) (hi : i < 2) (ht : t < 3) : (arma a i t).Conexo := by
  obtain ⟨F,hF⟩ := card_pos.mp (show 0 < (libres a).card by rw [tres]; decide)
  have hn := enLibres.mp hF
  refine ⟨⟨_,sitio hi t a⟩,?_⟩
  rintro Z hc ⟨p,hp,hz⟩ q hq
  have he : Vertice.sitio 0 ∈ Z ↔ Vertice.sitio 1 ∈ Z := by
    constructor
    · intro h
      simpa [arma,Puerto.vertice,hn] using hc _ (directo (by decide : 0 < 2) hn i t) h
    · intro h
      simpa [arma,Puerto.vertice,hn] using hc _ (directo (by decide : 1 < 2) hn i t) h
  have hs (j) (hj : j < 2) : Vertice.sitio j ∈ Z ↔ Vertice.sitio 0 ∈ Z := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rfl
    · exact he.symm
  have hk : Vertice.nudo 0 ∈ Z ↔ Vertice.sitio i ∈ Z := by
    constructor
    · intro h
      simpa [arma,Puerto.vertice,ht] using hc _ (nudo ht a i t) h
    · intro h
      simpa [arma,Puerto.vertice,hi] using hc _ (sitio hi t a) h
  have ha (p) (hp : p ∈ (arma a i t).Puertos) :
      p.vertice ∈ Z ↔ Vertice.sitio 0 ∈ Z := by
    rcases puertos hp with rfl|⟨j,hj,G,hG,rfl⟩|rfl|⟨u,hu,hu',rfl⟩
    · exact hs i hi
    · exact hs j hj
    · exact hk.trans (hs i hi)
    · exact hk.trans (hs i hi)
  exact (ha q hq).mpr ((ha p hp).mp hz)

theorem rango (a : Fam) (i t : ℕ) : (arma a i t).rango = 2 := by
  have hu (F) (hf : F ∈ libres a) : (arma a i t).Unido F 0 1 := by
    have hn := enLibres.mp hf
    exact ⟨Nat.zero_lt_two,Nat.one_lt_two,((sitio_mem ..).mp (directo (by decide : 0 < 2) hn i t)).2,
      ((sitio_mem ..).mp (directo (by decide : 1 < 2) hn i t)).2,rfl,rfl,
      Or.inl (by simp [arma,hn])⟩
  obtain ⟨F,hF,G,hG,hn⟩ := one_lt_card.mp (show 1 < (libres a).card by rw [tres]; decide)
  exact rangoDos rfl hn (hu F hF) (hu G hG)

theorem unPar (hv : D.Valido) (he : (extremos D).card = 2) : D.k = 1 := by
  have hh : (extremos D).card ≤ 2 * D.k := fn_campo hv
  apply le_antisymm _ (by omega)
  by_contra! hn
  unfold Diagrama.k at hn
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hn
  obtain ⟨hp,ht,ho⟩ := mem_filter.mp hp
  obtain ⟨hq,ht',ho'⟩ := mem_filter.mp hq
  have hs : ({p,q} : Finset Puerto) = extremos D := by
    refine eq_of_subset_of_card_le ?_ (by simp [he,hne])
    exact insert_subset (mem_filter.mpr ⟨hp,ht⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,ht'⟩))
  obtain ⟨hm,hi,hp',hy⟩ := v_par hv hp
  have hx : D.par p ∈ extremos D := mem_filter.mpr ⟨hm,hy.trans ht⟩
  rw [← hs,mem_insert,mem_singleton] at hx
  have heq := hx.resolve_left hp'
  rw [← heq,hi] at ho'
  exact (not_lt.mpr ho.le) ho'

theorem una (a : Fam) (i : ℕ) (ht : t < 3) :
    identidades (arma a i t) 0 = {.nudo 0 t} := by
  ext p
  rw [identidades,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨u,hu,rfl⟩ := enBoca.mp hp
    change u < 3 at hu
    by_cases h : u = t
    · rw [h]
    simp [arma,hu,h] at he
  · rintro rfl
    exact ⟨enBoca.mpr ⟨t,ht,rfl⟩,by simp [arma]⟩

theorem campo (a : Fam) (hi : i < 2) (ht : t < 3) : (arma a i t).k = 1 := by
  have hx : extremos (arma a i t) = puntas (arma a i t) 0 := by
    refine Subset.antisymm ?_ (enExtremos (D:=arma a i t) Nat.zero_lt_one)
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    rcases puertos hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
    · simp [arma] at hc
    · simp [arma] at hc
    · simp [arma] at hc
    · exact mem_sdiff.mpr ⟨enBoca.mpr ⟨u,hu,rfl⟩,by rw [una a i ht]; simp [hn]⟩
  have he := total (arma a i t) 0
  rw [una a i ht,card_singleton,show (arma a i t).puertos 0 = 3 from rfl] at he
  apply unPar (valido a hi ht)
  rw [hx]
  omega

theorem perteneceReal (a : Fam) (hi : i < 2) (ht : t < 3) :
    arma a i t ∈ grupo .simple := by
  have hf : (arma a i t).f = 0 := by
    have hn : ¬libre (arma a i t) 0 := by
      intro h
      exact h ⟨i,a,t,hi,((sitio_mem ..).mp (sitio hi t a)).2,rfl,by simp [arma,hi]⟩
    rw [← ReinasEtiquetas.Siete.libres,show (arma a i t).m = 1 from rfl,range_one]
    simp [filter_singleton,hn]
  have hk := campo a hi ht
  have hr := rango a i t
  refine (pertenece .simple).mpr ⟨mem_filter.mpr ⟨?_,rfl,hr⟩,rfl,hf,hk,rfl,?_⟩
  · apply ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
    refine ⟨valido a hi ht,conexo a hi ht,rfl,?_⟩
    have hx : (arma a i t).xb = 0 := by simp [Diagrama.xb,arma]
    simp only [Diagrama.coste,hr,hf,hk,hx,show (arma a i t).q = 2 from rfl]
    norm_num
  · rw [una a i ht,card_singleton]

/-- El único puerto fijado permite recuperar el sitio por la pareja
involutiva. Los otros dos puertos agotan todos los extremos de campo. -/
theorem fijado (h : D ∈ grupo .simple) :
    ∃ i < 2, ∃ t < 3, identidades D 0 = {.nudo 0 t} ∧
      D.par (.nudo 0 t) = .sitio i (D.fam 0) ∧ extremos D = puntas D 0 := by
  obtain ⟨hd,hm,_,hk,hu,he⟩ := (pertenece .simple).mp h
  have hf := (catalogada hd).1
  have h₀ : 0 < D.m := by omega
  obtain ⟨p,hp⟩ := card_eq_one.mp he
  have hp' : p ∈ identidades D 0 := by rw [hp]; exact mem_singleton_self _
  obtain ⟨t,ht,rfl⟩ := enBoca.mp (mem_filter.mp hp').1
  have hc := ReinasEtiquetas.Siete.cobertura hf h₀ hp'
  obtain ⟨i,hi,ha⟩ := mem_image.mp hc
  have hi' := mem_range.mp hi
  rw [hf.sitios] at hi'
  have hs : Puerto.sitio i (D.fam 0) ∈ D.Puertos := by
    by_contra hn
    have hx := (v_fuera hf.valida hn).1
    rw [ha] at hx
    contradiction
  refine ⟨i,hi',t,by omega,hp,?_,?_⟩
  · rw [← ha]
    exact (v_par hf.valida hs).2.1
  · symm
    refine eq_of_subset_of_card_le (enExtremos h₀) ?_
    have h₁ := total D 0
    have h₂ : (extremos D).card ≤ 2*D.k := fn_campo hf.valida
    omega

theorem recupera (h : D ∈ grupo .simple) :
    ∃ i < 2, ∃ t < 3, D = arma (D.fam 0) i t := by
  obtain ⟨hd,hm,_,_,hu,_⟩ := (pertenece .simple).mp h
  have hf := (catalogada hd).1
  have hq := hf.sitios
  obtain ⟨i,hi,t,ht,he,ha,hx⟩ := fijado h
  let A₀ := D.fam 0
  have hp := (nudo_mem D 0 t).mpr ⟨by omega,by omega⟩
  obtain ⟨h₁,h₂,_,_⟩ := v_par hf.valida hp
  rw [ha] at h₁ h₂
  have h₃ : A₀ ∈ D.dirs i := ((sitio_mem ..).mp h₁).2
  have h₄ : D.tipo (.nudo 0 t) = .identidad :=
    (mem_filter.mp (show Puerto.nudo 0 t ∈ identidades D 0 by rw [he]; simp)).2
  have hcampo (p) (hp : p ∈ extremos D) :
      ∃ u < 3, u ≠ t ∧ p = Puerto.nudo 0 u := by
    rw [hx,puntas,he] at hp
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hp
    obtain ⟨u,hu',rfl⟩ := enBoca.mp hb
    refine ⟨u,by omega,?_,rfl⟩
    exact fun e => hn (by rw [e]; simp)
  have htipo (j F) (hp : Puerto.sitio j F ∈ D.Puertos) :
      D.tipo (.sitio j F) = .identidad := by
    cases h : D.tipo (.sitio j F) with
    | identidad => rfl
    | campo =>
      obtain ⟨_,_,_,h'⟩ := hcampo _ (mem_filter.mpr ⟨hp,h⟩)
      contradiction
  have hdirecto (j) (hj : j < 2) (F) (hF : F ∈ D.dirs j) :
      (j = i ∧ F = A₀) ∨ (F ≠ A₀ ∧ F ∈ D.dirs (1-j) ∧
        D.par (.sitio j F) = .sitio (1-j) F) := by
    have hs := (sitio_mem D j F).mpr ⟨by omega,hF⟩
    obtain ⟨hq',hb,hne,hg⟩ := v_par hf.valida hs
    have ht' := htipo j F hs
    have hfa := (v_ident hf.valida hs ht').1
    cases hp' : D.par (.sitio j F) with
    | marca => simp [hp',marca_mem,hf.marca] at hq'
    | nudo k u =>
      rw [hp'] at hq' hb hg
      obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hq'
      have : k = 0 := by omega
      subst k
      have hb' : Puerto.nudo 0 u ∈ identidades D 0 :=
        mem_filter.mpr ⟨enBoca.mpr ⟨u,hU,rfl⟩,hg.trans ht'⟩
      rw [he,mem_singleton] at hb'
      rw [hb',ha] at hb
      exact .inl (Puerto.sitio.inj hb.symm)
    | sitio l G =>
      rw [hp'] at hq' hb hne hfa
      have hGF : G = F := hfa
      subst G
      obtain ⟨hl,hG⟩ := (sitio_mem ..).mp hq'
      have hlj : l ≠ j := fun e => hne (by rw [e])
      have hl' : l = 1-j := by omega
      have hn : F ≠ A₀ := by
        intro hn
        change F = D.fam 0 at hn
        subst F
        rcases (show j = i ∨ l = i by omega) with e|e
        · rw [e,h₂] at hp'
          contradiction
        · rw [e,h₂] at hb
          contradiction
      exact .inr ⟨hn,hl' ▸ hG,by rw [hl']⟩
  have hs : D.dirs (1-i) = libres A₀ := by
    have hj : 1-i < 2 := by omega
    refine eq_of_subset_of_card_le ?_ ?_
    · intro F hF
      rcases hdirecto (1-i) hj F hF with ⟨he,_⟩|⟨hn,_,_⟩
      · omega
      exact enLibres.mpr hn
    · rw [tres]
      have hc := v_card hf.valida (i:=1-i) (by omega)
      omega
  have hfull : D.dirs i = univ := by
    apply eq_univ_of_forall
    intro F
    by_cases hn : F = A₀
    · rw [hn]; exact h₃
    have hF : F ∈ D.dirs (1-i) := hs.symm ▸ (enLibres.mpr hn)
    rcases hdirecto (1-i) (by omega) F hF with ⟨_,h'⟩|⟨_,hu',_⟩
    · contradiction
    rw [show 1-(1-i) = i by omega] at hu'
    exact hu'
  have hdirs : D.dirs = (arma A₀ i t).dirs := by
    funext j
    by_cases hj : j < 2
    · by_cases he : j = i
      · subst j
        simpa [arma,hi] using hfull
      have hj' : j = 1-i := by omega
      simpa [arma,hj,he] using (show D.dirs j = libres A₀ by rw [hj',hs])
    · simpa [arma,hj] using v_dirs hf.valida (i:=j) (by omega)
  have hnudo (u) (hu' : u < 3) (hn : u ≠ t) :
      D.par (.nudo 0 u) = .nudo 0 (otro t u) ∧ D.tipo (.nudo 0 u) = .campo := by
    have hu'' : Puerto.nudo 0 u ∈ extremos D := by
      rw [hx,puntas,he]
      exact mem_sdiff.mpr ⟨enBoca.mpr ⟨u,by omega,rfl⟩,by simp [hn]⟩
    obtain ⟨hp',ht'⟩ := mem_filter.mp hu''
    obtain ⟨hq',_,hne,hg⟩ := v_par hf.valida hp'
    obtain ⟨v,hv,hv',hb⟩ := hcampo _ (mem_filter.mpr ⟨hq',hg.trans ht'⟩)
    have hvu : v ≠ u := fun e => hne (by rw [hb,e])
    exact ⟨by rw [hb,show v = otro t u by unfold otro; omega],ht'⟩
  have hpar (p) : D.par p = (arma A₀ i t).par p ∧ D.tipo p = (arma A₀ i t).tipo p := by
    by_cases hp' : p ∈ D.Puertos
    · cases p with
      | marca => simp [marca_mem,hf.marca] at hp'
      | sitio j F =>
        obtain ⟨hj,hF⟩ := (sitio_mem ..).mp hp'
        rw [hq] at hj
        have htipo' := htipo j F hp'
        rcases hdirecto j hj F hF with ⟨he',hf'⟩|⟨hne,_,hb⟩
        · rw [htipo',he',hf']
          simp [arma,hi,h₂,A₀]
        · simp [arma,hj,hne,hb,htipo']
      | nudo k u =>
        obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hp'
        have : k = 0 := by omega
        subst k
        have hu' : u < 3 := by omega
        by_cases hn : u = t
        · subst u
          simp [arma,ht,ha,h₄,A₀]
        obtain ⟨hc,hg⟩ := hnudo u hu' hn
        simp [arma,hu',hn,hc,hg]
    have hp'' : p ∉ (arma A₀ i t).Puertos := by
      intro hh
      apply hp'
      cases p with
      | marca => simp [marca_mem,arma] at hh
      | sitio j F =>
        rw [sitio_mem] at hh ⊢
        rw [hdirs,hq]
        exact hh
      | nudo k u =>
        obtain ⟨hk,hU⟩ := (nudo_mem ..).mp hh
        change k < 1 at hk
        have : k = 0 := by omega
        subst k
        change u < 3 at hU
        exact (nudo_mem ..).mpr ⟨by omega,by omega⟩
    obtain ⟨a₁,a₂⟩ := v_fuera hf.valida hp'
    obtain ⟨b₁,b₂⟩ := fuera hp''
    exact ⟨a₁.trans b₁.symm,a₂.trans b₂.symm⟩
  refine ⟨i,hi,t,ht,Diagrama.ext hq hdirs hm ?_ ?_ hf.marca
    (funext fun p => (hpar p).1) (funext fun p => (hpar p).2)⟩
  · funext k
    by_cases hk : k = 0
    · subst k; rfl
    simp [arma,hk,(v_norm hf.valida (κ:=k) (by omega)).2]
  · funext k
    by_cases hk : k = 0
    · subst k; exact hu
    simp [arma,hk,(v_norm hf.valida (κ:=k) (by omega)).1]

abbrev Dato := Fam × ℕ × ℕ

def opciones : Finset Dato := univ ×ˢ range 2 ×ˢ range 3

def diagrama (z : Dato) := arma z.1 z.2.1 z.2.2

theorem enOpciones (a : Fam) (i t : ℕ) :
    (a,i,t) ∈ opciones ↔ i < 2 ∧ t < 3 := by simp [opciones]

theorem inyectiva : Set.InjOn diagrama (↑opciones) := by
  rintro ⟨a,i,t⟩ hi ⟨b,j,u⟩ hj h
  change arma a i t = arma b j u at h
  obtain ⟨hi,ht⟩ := (enOpciones ..).mp hi
  obtain ⟨hj,hu⟩ := (enOpciones ..).mp hj
  have he : a = b := congrArg (fun D : Diagrama => D.fam 0) h
  subst b
  have hx := congrArg (fun D : Diagrama => D.par (.sitio i a)) h
  by_cases hn : i = j
  · subst j
    simp [arma,hi] at hx
    rw [hx]
  simp [arma,hi,hn] at hx

theorem biyeccion : Set.BijOn diagrama (↑opciones) (↑(grupo .simple)) := by
  refine ⟨?_,inyectiva,?_⟩
  · rintro ⟨a,i,t⟩ h
    obtain ⟨hi,ht⟩ := (enOpciones ..).mp h
    exact perteneceReal a hi ht
  · intro D h
    obtain ⟨i,hi,t,ht,he⟩ := recupera h
    exact ⟨(D.fam 0,i,t),(enOpciones ..).mpr ⟨hi,ht⟩,he.symm⟩

def directas (a : Fam) := (libres a).image (Puerto.sitio 0)

theorem cardDirectas (a : Fam) : (directas a).card = 3 := by
  have hi : Function.Injective (Puerto.sitio 0) := fun _ _ h => (Puerto.sitio.inj h).2
  rw [directas,card_image_of_injective _ hi,tres]

theorem directasPrimeras (a : Fam) (i t : ℕ) : directas a ⊆ (arma a i t).primeros := by
  intro p hp
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
  have hn := enLibres.mp hF
  exact mem_filter.mpr ⟨directo (by decide : 0 < 2) hn i t,
    by simpa [arma,hn] using antes F F⟩

def nucleo (a : Fam) : ℂ := par (natural a) (natural a)

theorem lectura (hi : i < 2) (ht : t < 3) (hp : p ∈ (arma a i t).primeros) :
    arco (arma a i t) p =
      (if p ∈ directas a then -1 else 1) *
      (if (arma a i t).tipo p = .campo then nucleo a else 1) := by
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  rcases puertos hp with rfl|⟨j,hj,F,hn,rfl⟩|rfl|⟨u,hu,hn,rfl⟩
  · have hx : Puerto.sitio i a ∉ directas a := by
      intro hx
      obtain ⟨G,hG,hg⟩ := mem_image.mp hx
      exact enLibres.mp hG (Puerto.sitio.inj hg).2
    simp [arco,signo,arma,Puerto.esNudo,hi,hx]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have hx : Puerto.sitio 0 F ∈ directas a := mem_image_of_mem _ (enLibres.mpr hn)
      simp [arco,signo,arma,Puerto.esNudo,hn,hx]
    · simp [arma,hn,not_lt.mpr (antes F F).le] at ho
  · simp [arco,signo,arma,Puerto.esNudo,directas,ht]
  · simp [arco,signo,arma,Puerto.esNudo,directas,hu,hn,nucleo,Diagrama.famP]

theorem peso (a : Fam) (hi : i < 2) (ht : t < 3) :
    contraccion (arma a i t) = -nucleo a := by
  have he : ((arma a i t).primeros.filter (fun p => p ∈ directas a)) = directas a := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨directasPrimeras a i t h,h⟩⟩
  have hc : ((arma a i t).primeros.filter
      (fun p => (arma a i t).tipo p = .campo)).card = 1 := by
    rw [Diagrama.primeros,filter_filter]
    have hk := campo a hi ht
    unfold Diagrama.k at hk
    simpa only [and_comm] using hk
  rw [contraccion,prod_congr rfl (fun _ hp => lectura hi ht hp),prod_mul_distrib,
    ← prod_filter,← prod_filter,he,prod_const,prod_const,cardDirectas,hc]
  ring

theorem modelo : ReinasEtiquetas.Siete.importe .simple =
    1/6 * ∑ z ∈ opciones, -nucleo z.1 := by
  rw [ReinasEtiquetas.Siete.interior,ReinasEtiquetas.Siete.factor]
  congr 1
  symm
  refine sum_bij (fun z _ => diagrama z) (fun _ h => biyeccion.1 h)
    (fun _ h _ g => inyectiva h g) (fun _ h => by
      obtain ⟨z,hz,he⟩ := biyeccion.2.2 h
      exact ⟨z,hz,he⟩) ?_
  rintro ⟨a,i,t⟩ h
  obtain ⟨hi,ht⟩ := (enOpciones ..).mp h
  exact (peso a hi ht).symm

theorem importe : ReinasEtiquetas.Siete.importe .simple = -(3/2) := by
  rw [modelo,opciones,sum_product]
  simp only [sum_const,card_product,card_range,nsmul_eq_mul,sumaFam]
  simp [nucleo,par,natural,
    show Fam.C ≠ Fam.R by decide,
    show Fam.D ≠ Fam.R by decide, show Fam.D ≠ Fam.C by decide,
    show Fam.A ≠ Fam.R by decide, show Fam.A ≠ Fam.C by decide]
  norm_num

end
end ReinasNudos.Puentes

