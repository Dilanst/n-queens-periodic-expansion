import ReinasNexos.Cadenas

/-! Los dos nudos cúbicos llevan etiquetas 0,1. Sus familias F,G
pueden coincidir. Cada apertura de dos paralelas distingue la arista
elemental por el puerto de menor orden de su par. -/
namespace ReinasNexos.Paralelas
open Finset ReinasCoste ReinasCorrespondencia ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800

abbrev Tres := Fin 3
abbrev Perm := Equiv.Perm Tres

def L (i : Tres) : Puerto := .nudo 0 i
def R (i : Tres) : Puerto := .nudo 1 i

theorem L_inj : Function.Injective L := fun _ _ e => Fin.ext (Puerto.nudo.inj e).2
theorem R_inj : Function.Injective R := fun _ _ e => Fin.ext (Puerto.nudo.inj e).2

def une (σ : Perm) (p : Puerto) : Puerto :=
  match p with
  | .nudo 0 t => if h : t < 3 then R (σ ⟨t,h⟩) else p
  | .nudo 1 t => if h : t < 3 then L (σ.symm ⟨t,h⟩) else p
  | _ => p

variable (F G : Fam) (σ : Perm) (i : Tres)

def triple : Diagrama where
  q := 0
  dirs := fun _ => ∅
  m := 2
  fam := fun k => if k = 0 then F else if k = 1 then G else .R
  puertos := fun k => if k < 2 then 3 else 0
  marca := none
  par := une σ
  tipo := fun p => if une σ p = p then .identidad else .campo

theorem izq : (triple F G σ).par (L i) = R (σ i) := by
  change une σ (.nudo 0 i) = _
  simp [une,i.isLt]

theorem der : (triple F G σ).par (R i) = L (σ.symm i) := by
  change une σ (.nudo 1 i) = _
  simp [une,i.isLt]

theorem memL : L i ∈ (triple F G σ).Puertos :=
  (nudo_mem _ _ _).mpr ⟨by change 0 < (2:ℕ); decide,i.isLt⟩

theorem memR : R i ∈ (triple F G σ).Puertos :=
  (nudo_mem _ _ _).mpr ⟨by change 1 < (2:ℕ); decide,i.isLt⟩

theorem tipoL : (triple F G σ).tipo (L i) = .campo := by
  change (if (triple F G σ).par (L i) = L i then Tipo.identidad else .campo) = _
  rw [izq]
  simp [L,R]

theorem tipoR : (triple F G σ).tipo (R i) = .campo := by
  change (if (triple F G σ).par (R i) = R i then Tipo.identidad else .campo) = _
  rw [der]
  simp [L,R]

theorem dosLados {p : Puerto} (h : p ∈ (triple F G σ).Puertos) :
    (∃ i, p = L i) ∨ (∃ i, p = R i) := by
  cases p with
  | sitio j f => have := ((sitio_mem _ _ _).mp h).1; exact (Nat.not_lt_zero j this).elim
  | marca => simp [marca_mem,triple] at h
  | nudo k t =>
    obtain ⟨hk,ht⟩ := (nudo_mem _ _ _).mp h
    change k < 2 at hk
    have ht' : t < 3 := by simpa [triple,hk] using ht
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact Or.inl ⟨⟨t,ht'⟩,rfl⟩
    · exact Or.inr ⟨⟨t,ht'⟩,rfl⟩

theorem valido : (triple F G σ).Valido := by
  refine ⟨?_,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro j h
    exact (Nat.not_lt_zero j h).elim
  · intro k hk
    change k < 2 at hk
    simp [triple,hk]
  · intro k hk
    change 2 ≤ k at hk
    simp [triple,not_lt.mpr hk,show k ≠ 0 by omega,show k ≠ 1 by omega]
  · intro f h
    cases h
  · intro p hp
    rcases dosLados F G σ hp with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [izq,der,σ.symm_apply_apply,tipoR,tipoL]
      exact ⟨memR _ _ _ _,rfl,by simp [L,R],rfl⟩
    · rw [der,izq,σ.apply_symm_apply,tipoL,tipoR]
      exact ⟨memL _ _ _ _,rfl,by simp [L,R],rfl⟩
  · intro p hp
    have h : une σ p = p := by
      cases p with
      | sitio => rfl
      | marca => rfl
      | nudo k t =>
        by_cases hk : k < 2
        · have ht : ¬t < 3 := fun ht => hp ((nudo_mem _ _ _).mpr
            ⟨hk,by simpa [triple,hk] using ht⟩)
          rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;> simp [une,ht]
        · obtain ⟨l,he⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
          subst k
          rfl
    exact ⟨h,if_pos h⟩
  · intro p hp ht
    rcases dosLados F G σ hp with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [tipoL] at ht
      contradiction
    · rw [tipoR] at ht
      contradiction

theorem conexo : (triple F G σ).Conexo := by
  refine ⟨⟨_,memL F G σ 0⟩,?_⟩
  rintro T ht ⟨p,hp,he⟩ q hq
  have h : Vertice.nudo 0 ∈ T ∧ Vertice.nudo 1 ∈ T := by
    have hf := ht p hp he
    rcases dosLados F G σ hp with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [izq] at hf
      exact ⟨he,hf⟩
    · rw [der] at hf
      exact ⟨hf,he⟩
  rcases dosLados F G σ hq with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact h.1
  · exact h.2

def primero : Puerto :=
  if (L i).orden < (R (σ i)).orden then L i else R (σ i)

theorem primero_inj : Function.Injective (primero σ) := by
  intro i j h
  unfold primero at h
  split_ifs at h
  · exact L_inj h
  · simp [L,R] at h
  · simp [L,R] at h
  · exact σ.injective (R_inj h)

theorem aristas : enlaces (triple F G σ) = univ.image (primero σ) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,_,ho⟩ := mem_filter.mp hp
    rcases dosLados F G σ hp with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [izq] at ho
      exact mem_image.mpr ⟨j,mem_univ _,if_pos ho⟩
    · rw [der] at ho
      exact mem_image.mpr ⟨σ.symm j,mem_univ _,by rw [primero,σ.apply_symm_apply,if_neg (not_lt.mpr ho.le)]⟩
  · intro hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    unfold primero
    split
    · exact mem_filter.mpr ⟨memL _ _ _ _,tipoL _ _ _ _,by rw [izq]; assumption⟩
    · rename_i hn
      have hne : (L j).orden ≠ (R (σ j)).orden := by
        intro e
        have := orden_inj e
        simp [L,R] at this
      exact mem_filter.mpr ⟨memR _ _ _ _,tipoR _ _ _ _,
        by rw [der,σ.symm_apply_apply]; omega⟩

theorem tres : (triple F G σ).k = 3 := by
  change (enlaces (triple F G σ)).card = _
  rw [aristas,card_image_of_injective _ (primero_inj σ),card_univ,Fintype.card_fin]

theorem coste : (triple F G σ).coste = 1 := by
  rw [Diagrama.coste,tres,Primera.rangoUno (D:=triple F G σ) (by change (0:ℕ) ≤ 1; decide)]
  norm_num [Diagrama.f,Diagrama.xb,triple]

theorem triple_inj : Function.Injective (triple F G) := by
  intro σ τ e
  apply Equiv.ext
  intro i
  apply R_inj
  rw [← izq F G,← izq F G,e]

def catalogo : Finset (Diagrama × Puerto) :=
  univ.image fun a : Perm × Tres => (triple F G a.1,primero a.1 a.2)

theorem dieciocho : (catalogo F G).card = 18 := by
  have hi : Function.Injective (fun a : Perm × Tres => (triple F G a.1,primero a.1 a.2)) := by
    rintro ⟨σ,i⟩ ⟨τ,j⟩ h
    have e : σ = τ := triple_inj F G (congrArg Prod.fst h)
    subst τ
    have e' : i = j := primero_inj σ (congrArg Prod.snd h)
    exact congrArg (Prod.mk σ) e'
  unfold catalogo
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod]
  norm_num [Perm,Tres,Fintype.card_perm,Nat.factorial]

/-- El criterio sólo exige la forma de los nudos, además de la validez.
La envolvente del catálogo se comprobará en los dos sentidos. -/
structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  sinSitios : D.q = 0
  vacio : D.marca = none
  dos : D.m = 2
  cero : D.fam 0 = F
  uno : D.fam 1 = G
  tres : ∀ k < D.m, D.puertos k = 3
  cruza : ∀ p ∈ enlaces D, p.vertice ≠ (D.par p).vertice

theorem forma : Forma F G (triple F G σ) := by
  refine ⟨valido F G σ,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro k hk
    change k < 2 at hk
    simp [triple,hk]
  · intro p hp
    rcases dosLados F G σ (mem_filter.mp hp).1 with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [izq]
      simp [L,R,Puerto.vertice]
    · rw [der]
      simp [L,R,Puerto.vertice]

variable {F G} {D : Diagrama}

theorem mismos (h : Forma F G D) :
    D.Puertos = (triple F G σ).Puertos := by
  ext p
  cases p with
  | sitio i f => simp [sitio_mem,h.sinSitios,triple]
  | marca => simp [marca_mem,h.vacio,triple]
  | nudo k t =>
    by_cases hk : k < D.m
    · simp only [nudo_mem,h.tres k hk,h.dos]
      rw [h.dos] at hk
      simp [triple,hk]
    · rw [h.dos] at hk
      simp [nudo_mem,h.dos,hk,triple]

theorem campo (h : Forma F G D) {p : Puerto} (hp : p ∈ D.Puertos) :
    D.tipo p = .campo := by
  have hn (v) (hv : v ∈ D.Puertos) : v.esNudo = true := by
    rw [mismos (Equiv.refl Tres) h] at hv
    rcases dosLados _ _ _ hv with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rfl
  cases ht : D.tipo p with
  | campo => rfl
  | identidad => exact ((v_ident h.valida hp ht).2
      ⟨hn p hp,hn _ (v_par h.valida hp).1⟩).elim

theorem vecino (h : Forma F G D) (i : Tres) : ∃ j, D.par (L i) = R j := by
  have hp : L i ∈ D.Puertos := by rw [mismos (Equiv.refl Tres) h]; exact memL _ _ _ _
  obtain ⟨hp',hinv,hne,_⟩ := v_par h.valida hp
  have hg : (L i).vertice ≠ (D.par (L i)).vertice := by
    have hn : (L i).orden ≠ (D.par (L i)).orden := fun e => hne (orden_inj e).symm
    rcases Nat.lt_or_gt_of_ne hn with hl|hl
    · exact h.cruza _ (mem_filter.mpr ⟨hp,campo h hp,hl⟩)
    · have hh := h.cruza (D.par (L i))
        (mem_filter.mpr ⟨hp',campo h hp',by rw [hinv]; exact hl⟩)
      rw [hinv] at hh
      exact Ne.symm hh
  rw [mismos (Equiv.refl Tres) h] at hp'
  rcases dosLados _ _ _ hp' with ⟨j,e⟩|a
  · rw [e] at hg
    exact (hg rfl).elim
  · exact a

theorem permuta (h : Forma F G D) : ∃ σ : Perm, ∀ i, D.par (L i) = R (σ i) := by
  choose f hf using vecino h
  have hi : Function.Injective f := by
    intro i j e
    have hm (k) : L k ∈ D.Puertos := by rw [mismos (Equiv.refl Tres) h]; exact memL _ _ _ _
    apply L_inj
    calc
      _ = D.par (R (f i)) := by rw [← hf]; exact (v_par h.valida (hm i)).2.1.symm
      _ = D.par (R (f j)) := by rw [e]
      _ = _ := by rw [← hf]; exact (v_par h.valida (hm j)).2.1
  exact ⟨Equiv.ofBijective f hi.bijective_of_finite,hf⟩

theorem recupera (h : Forma F G D) : ∃ σ : Perm, D = triple F G σ := by
  obtain ⟨σ,he⟩ := permuta h
  have hv := h.valida
  have hp := mismos σ h
  have hv' := valido F G σ
  refine ⟨σ,?_⟩
  apply Diagrama.ext
  · exact h.sinSitios
  · exact funext fun i => v_dirs hv (by rw [h.sinSitios]; omega)
  · exact h.dos
  · funext k
    rcases show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega with rfl|rfl|hk
    · exact h.cero
    · exact h.uno
    · have e := (v_norm hv (show D.m ≤ k by rw [h.dos]; exact hk)).2
      simp [triple,e,show k ≠ 0 by omega,show k ≠ 1 by omega]
  · funext k
    by_cases hk : k < D.m
    · rw [h.tres k hk]
      rw [h.dos] at hk
      simp [triple,hk]
    · rw [(v_norm hv (not_lt.mp hk)).1]
      rw [h.dos] at hk
      simp [triple,hk]
  · exact h.vacio
  · funext p
    by_cases hm : p ∈ D.Puertos
    · rw [hp] at hm
      rcases dosLados F G σ hm with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [he,izq]
      · have hx := he (σ.symm i)
        rw [σ.apply_symm_apply] at hx
        have hl : L (σ.symm i) ∈ D.Puertos := by rw [hp]; exact memL _ _ _ _
        rw [der,← hx]
        exact (v_par hv hl).2.1
    · exact (v_fuera hv hm).1.trans (v_fuera hv' (by rw [← hp]; exact hm)).1.symm
  · funext p
    by_cases hm : p ∈ D.Puertos
    · exact (campo h hm).trans (campo (forma F G σ) (by rw [← hp]; exact hm)).symm
    · exact (v_fuera hv hm).2.trans (v_fuera hv' (by rw [← hp]; exact hm)).2.symm

theorem pertenece {p : Puerto} :
    (D,p) ∈ catalogo F G ↔ Forma F G D ∧ p ∈ enlaces D := by
  constructor
  · intro h
    obtain ⟨⟨σ,i⟩,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨forma F G σ,by rw [aristas]; exact mem_image_of_mem _ (mem_univ _)⟩
  · rintro ⟨h,hp⟩
    obtain ⟨σ,rfl⟩ := recupera h
    rw [aristas] at hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(σ,i),mem_univ _,rfl⟩

variable (F G)

/-- Coeficientes exteriores de redAbierta y terminoAbierto. -/
def factor (T : Tablero) (D : Diagrama) : ℂ :=
  ((1 / ((D.q.factorial : ℝ)*D.m.factorial) : ℝ) : ℂ) *
    (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T : ℝ) : ℂ)

theorem factorTriple (T : Tablero) :
    factor T (triple F G σ) = 1/18 := by
  have he : (∏ κ : Fin (triple F G σ).m, pesoNudo ((triple F G σ).puertos κ)) =
      pesoNudo 3 * pesoNudo 3 :=
    Fin.prod_univ_two (fun κ => pesoNudo ((triple F G σ).puertos κ))
  rw [factor,he]
  norm_num [triple,Diagrama.pesoMarca,pesoNudo,Nat.factorial]

theorem normaliza (T : Tablero) (z : ℂ) :
    (∑ x ∈ catalogo F G, factor T x.1 * z) = z := by
  have hf (x : Diagrama × Puerto) (hx : x ∈ catalogo F G) :
      factor T x.1 * z = 1/18 * z := by
    obtain ⟨⟨σ,i⟩,_,rfl⟩ := mem_image.mp hx
    exact congrArg (· * z) (factorTriple F G σ T)
  rw [sum_congr rfl hf,sum_const,dieciocho,nsmul_eq_mul]
  ring

section Apertura
variable {F G}

/-- El campo elemental se recupera de la ficha, sin orientar las dos
inserciones de longitud uno entre sí. -/
theorem distingue (A : Ficha D) (hv : D.Valido) (hq : D.q = 0)
    (h : Cadenas.Paralelas A) :
    ∃! v, (D,v) ∈ catalogo (D.fam 0) (D.fam 1) ∧ longitud (A.cadena v) = 0 ∧
      ∀ t ∈ enlaces D, t ≠ v → longitud (A.cadena t) = 1 ∧ tramos (A.cadena t) = ∅ := by
  obtain ⟨hm,hm',hk,hu,hc,p,hp,r,hr,hne,hl,hl',hz,hz',ha⟩ := h
  have hf : Forma (D.fam 0) (D.fam 1) D := by
    refine ⟨hv,hq,hm,hm',rfl,rfl,hu,?_⟩
    intro t ht
    obtain ⟨k,l,a,b,he,he',hn,_⟩ := hc t ht
    rw [he',he]
    simp [Puerto.vertice,hn]
  have hrp : r ∈ (enlaces D).erase p := mem_erase.mpr ⟨hne,hr⟩
  have hs : (((enlaces D).erase p).erase r).card = 1 := by
    rw [card_erase_of_mem hrp,card_erase_of_mem hp,show (enlaces D).card = D.k from rfl,hk]
  obtain ⟨v,he⟩ := card_eq_one.mp hs
  have hm' : v ∈ ((enlaces D).erase p).erase r := by rw [he]; simp
  obtain ⟨hvr,hv'⟩ := mem_erase.mp hm'
  obtain ⟨hvp,hv'⟩ := mem_erase.mp hv'
  have ht (t) (ht : t ∈ enlaces D) (htv : t ≠ v) :
      longitud (A.cadena t) = 1 ∧ tramos (A.cadena t) = ∅ := by
    by_cases he' : t = p
    · subst t
      exact ⟨hl,hz⟩
    by_cases he'' : t = r
    · subst t
      exact ⟨hl',hz'⟩
    have ha' : t ∈ ((enlaces D).erase p).erase r :=
      mem_erase.mpr ⟨he'',mem_erase.mpr ⟨he',ht⟩⟩
    rw [he,mem_singleton] at ha'
    exact (htv ha').elim
  refine ⟨v,⟨pertenece.mpr ⟨hf,hv'⟩,ha v hv' hvp hvr,ht⟩,?_⟩
  rintro u ⟨he',hu',_⟩
  by_contra hn
  have := (ht u (pertenece.mp he').2 hn).1
  omega

open ReinasExtraccion ReinasEmpareja

variable {ι : Type} (S A B : Finset Linea) (s ρ : ℝ) (N : ℕ) (I : Finset ι)
  (Y : Linea → Linea → ι → ℂ → ℂ)

def base (x y : Linea) : ℂ :=
  let P := arista S (eTorres A B s) (pTorres A B s) (hPaq ρ N I Y) N x y
  let J := leeArista S (eTorres A B s) (tramosTorres A B s) (Cadenas.indiceH ρ N I Y) N x y
  ∑ k ∈ P.claves with longitud (J k) = 0, P.peso k

theorem baseEq (x y : Linea) :
    base S A B s ρ N I Y x y = dTorres A B s x y := by
  dsimp only [base]
  rw [sum_filter]
  simp only [longitudArista,arista,unePaq,sum_sigma]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ N))]
  · simp [eTorres,atomoPaq]
  · intro k _ hk
    simp [hk]

def leePar (f : Linea → Linea → ℂ) (p : Puerto) (x y : Linea) :=
  if p.vertice = .nudo 0 then f x y else f y x

def aristaFija (v p : Puerto) (x y : Linea) : ℂ :=
  leePar (if p = v then base S A B s ρ N I Y else Cadenas.pura S A B s ρ N I Y 1)
    p x y

theorem pesoArista (h : 0 < N) (hAB : Disjoint A B) {x y : Linea}
    (hx : x ∈ S) (hy : y ∈ S)
    (hs : DobleTraza.H I Y x y = DobleTraza.H I Y y x) (v p : Puerto) :
    aristaFija S A B s ρ N I Y v p x y =
      if p = v then (dTorres A B s x y : ℂ) else (ρ:ℂ) * DobleTraza.H I Y x y := by
  have hu (a b : Linea) (ha : a ∈ S) (hb : b ∈ S) :
      Cadenas.pura S A B s ρ N I Y 1 a b = (ρ:ℂ) * DobleTraza.H I Y a b := by
    rw [Cadenas.pesoPuro S A B s ρ N I Y 0 h,Cadenas.uno S A B s ρ N I Y h ha hb,
      pow_zero,one_mul]
  unfold aristaFija leePar
  split_ifs <;>
    simp only [baseEq,← simetriaTorres hAB s x y,hu x y hx hy,hu y x hy hx,← hs]

theorem pesoParalelas (h : 0 < N) (hAB : Disjoint A B) {x y : Linea}
    (hx : x ∈ S) (hy : y ∈ S)
    (hs : DobleTraza.H I Y x y = DobleTraza.H I Y y x)
    {v : Puerto} (hv : (D,v) ∈ catalogo F G) :
    (∏ p ∈ enlaces D, aristaFija S A B s ρ N I Y v p x y) =
      (dTorres A B s x y : ℂ) * (ρ:ℂ)^2 * DobleTraza.H I Y x y ^ 2 := by
  obtain ⟨hf,hv⟩ := pertenece.mp hv
  have hc : (enlaces D).card = 3 := by
    obtain ⟨σ,rfl⟩ := recupera hf
    exact tres F G σ
  simp only [pesoArista S A B s ρ N I Y h hAB hx hy hs]
  rw [← mul_prod_erase _ _ hv,if_pos rfl]
  have he (p) (hp : p ∈ (enlaces D).erase v) :
      (if p = v then (dTorres A B s x y : ℂ) else (ρ:ℂ) * DobleTraza.H I Y x y) =
      (ρ:ℂ) * DobleTraza.H I Y x y := if_neg (mem_erase.mp hp).1
  rw [prod_congr rfl he,prod_const,card_erase_of_mem hv,hc]
  ring

theorem contrae (T : Tablero) (h : 0 < N) (hAB : Disjoint A B) {x y : Linea}
    (hx : x ∈ S) (hy : y ∈ S)
    (hs : DobleTraza.H I Y x y = DobleTraza.H I Y y x) :
    (∑ a ∈ catalogo F G, factor T a.1 *
      ∏ p ∈ enlaces a.1, aristaFija S A B s ρ N I Y a.2 p x y) =
      (dTorres A B s x y : ℂ) * (ρ:ℂ)^2 * DobleTraza.H I Y x y ^ 2 := by
  refine Eq.trans ?_ (normaliza F G T _)
  refine sum_congr rfl ?_
  rintro ⟨D,v⟩ hv
  exact congrArg (factor T D * ·) (pesoParalelas S A B s ρ N I Y h hAB hx hy hs hv)

end Apertura

end
end ReinasNexos.Paralelas
