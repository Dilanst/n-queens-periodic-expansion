import ReinasEnlace.Triple

namespace ReinasEnlace.Tres
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasFisica.Ordinarios (signo referencia)
open ReinasEnlace.Triple
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 2800000
set_option maxRecDepth 2800

variable {D : Diagrama} {a : Puerto} {k t : ℕ}

def grupo := (positivos referencia).filter (fun D => D.q = 3)

theorem datos (h : D ∈ grupo) :
    D.Valido ∧ D.marca = none ∧ D.q = 3 ∧ enlaces D = ∅ := by
  obtain ⟨h₁,hq⟩ := mem_filter.mp h
  obtain ⟨h₂,ha⟩ := mem_filter.mp (mem_filter.mp h₁).1
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 referencia).1.choose_spec.1 D).mp h₂
  have he : D.q + (enlaces D).card = 3 := ha.1
  exact ⟨hv,hm,hq,card_eq_zero.mp (by omega)⟩

theorem identidad (h : D ∈ grupo) (hp : a ∈ D.Puertos) : D.tipo a = .identidad := by
  obtain ⟨hv,_,_,he⟩ := datos h
  obtain ⟨hb,hb',hne,ht⟩ := v_par hv hp
  cases hs : D.tipo a with
  | identidad => rfl
  | campo =>
    have hi : a.orden ≠ (D.par a).orden := fun e => hne (orden_inj e).symm
    have hx : (enlaces D).Nonempty := by
      rcases lt_or_gt_of_ne hi with hu|hu
      · exact ⟨a,mem_filter.mpr ⟨hp,hs,hu⟩⟩
      · exact ⟨_,mem_filter.mpr ⟨hb,ht.trans hs,by rwa [hb']⟩⟩
    exact (hx.ne_empty he).elim

theorem vecino (h : D ∈ grupo) (hk : k < D.m) (ht : t < D.puertos k) :
    ∃ i < 3, D.par (.nudo k t) = .sitio i (D.fam k) := by
  obtain ⟨hv,hm,hq,_⟩ := datos h
  have hp := (nudo_mem D k t).mpr ⟨hk,ht⟩
  obtain ⟨hf,hn⟩ := v_ident hv hp (identidad h hp)
  have hm' := (v_par hv hp).1
  cases he : D.par (.nudo k t) with
  | marca => simp [he,marca_mem,hm] at hm'
  | nudo l u => simp [he,Puerto.esNudo] at hn
  | sitio i F =>
    rw [he] at hf hm'
    have hF : F = D.fam k := hf
    have hi := ((sitio_mem D i F).mp hm').1
    exact ⟨i,by omega,by rw [hF]⟩

def destinos (D : Diagrama) (k : ℕ) :=
  (range (D.puertos k)).image fun t => D.par (.nudo k t)

theorem todos (h : D ∈ grupo) (hk : k < D.m) :
    D.puertos k = 3 ∧ destinos D k = (range 3).image (fun i => Puerto.sitio i (D.fam k)) := by
  have hv := (datos h).1
  have hs : destinos D k ⊆ (range 3).image (fun i => Puerto.sitio i (D.fam k)) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨i,hi,he⟩ := vecino h hk (mem_range.mp ht)
    exact mem_image.mpr ⟨i,mem_range.mpr hi,he.symm⟩
  have hc : (destinos D k).card = D.puertos k := by
    unfold destinos
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro t ht u hu he
    have ht' := (v_par hv ((nudo_mem D k t).mpr ⟨hk,mem_range.mp ht⟩)).2.1
    have hu' := (v_par hv ((nudo_mem D k u).mpr ⟨hk,mem_range.mp hu⟩)).2.1
    exact (Puerto.nudo.inj (ht'.symm.trans ((congrArg D.par he).trans hu'))).2
  have hm := (card_le_card hs).trans (card_image_le.trans (card_range 3).le)
  have hi := v_puertos hv hk
  exact ⟨by omega,eq_of_subset_of_card_le hs (card_image_le.trans (by rw [card_range,hc];omega))⟩

theorem cubre (h : D ∈ grupo) (hk : k < D.m) {i : ℕ} (hi : i < 3) :
    ∃ t < 3, D.par (.nudo k t) = .sitio i (D.fam k) := by
  obtain ⟨hc,he⟩ := todos h hk
  have hx : Puerto.sitio i (D.fam k) ∈ destinos D k := by
    rw [he]
    exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  obtain ⟨t,ht,he'⟩ := mem_image.mp hx
  exact ⟨t,by simpa [hc] using ht,he'⟩

theorem inyecta (h : D ∈ grupo) : Set.InjOn D.fam (range D.m) := by
  intro k hk l hl he
  have hv := (datos h).1
  obtain ⟨t,ht,ha⟩ := cubre h (mem_range.mp hk) (i:=0) (by decide)
  obtain ⟨u,hu,hb⟩ := cubre h (mem_range.mp hl) (i:=0) (by decide)
  rw [he] at ha
  have ht' := (v_par hv ((nudo_mem D k t).mpr ⟨mem_range.mp hk,lt_of_lt_of_le ht (v_puertos hv (mem_range.mp hk))⟩)).2.1
  have hu' := (v_par hv ((nudo_mem D l u).mpr ⟨mem_range.mp hl,lt_of_lt_of_le hu (v_puertos hv (mem_range.mp hl))⟩)).2.1
  exact (Puerto.nudo.inj (ht'.symm.trans ((congrArg D.par (ha.trans hb.symm)).trans hu'))).1

def pares (D : Diagrama) := D.primeros.filter fun a =>
  a.esNudo = false ∧ (D.par a).esNudo = false

theorem signos (h : D ∈ grupo) :
    (∏ a ∈ D.primeros, signo D a) = (-1:ℂ)^(pares D).card := by
  rw [← prod_const,pares,prod_filter]
  refine prod_congr rfl fun a ha => ?_
  have hp := (mem_filter.mp ha).1
  have ht := identidad h hp
  have hn := (v_ident (datos h).1 hp ht).2
  cases he : a.esNudo <;> cases hf : (D.par a).esNudo <;>
    simp [signo,ht,he,hf] at hn ⊢

theorem termino (M : Fam → Fam → ℂ) (h : D ∈ grupo) :
    Paralelas.factor referencia D * (∏ a ∈ D.primeros, arco M D a) =
    (1 / (6 * (D.m.factorial:ℂ))) * (1/3:ℂ)^D.m * (-1:ℂ)^(pares D).card := by
  obtain ⟨_,hm,hq,he⟩ := datos h
  have hu : (∏ k : Fin D.m, pesoNudo (D.puertos k)) = (1/3:ℝ)^D.m := by
    rw [prod_congr rfl (fun k _ => congrArg pesoNudo (todos h k.isLt).1),prod_const,
      card_univ,Fintype.card_fin]
    norm_num [pesoNudo,Nat.factorial]
  rw [campos,he,prod_empty,mul_one,signos h,Paralelas.factor,hu,hq]
  norm_num [Diagrama.pesoMarca,hm,show Nat.factorial 3 = 6 by decide]

theorem constante (M N : Fam → Fam → ℂ) : coeficiente M 3 = coeficiente N 3 := by
  unfold coeficiente
  exact sum_congr rfl fun D hD => (termino M hD).trans (termino N hD).symm

def clase (D : Diagrama) := (D.m,(pares D).card)
def clases : Finset (ℕ × ℕ) := {(4,0),(3,1),(2,2),(1,3),(3,0)}
def peso (p : ℕ × ℕ) : ℂ :=
  (1 / (6 * (p.1.factorial:ℂ))) * (1/3:ℂ)^p.1 * (-1:ℂ)^p.2

def cantidad (p : ℕ × ℕ) := (grupo.filter (fun D => clase D = p)).card

def patrones (p : ℕ × ℕ) : ℕ :=
  if p = (4,0) then 1 else if p = (3,1) then 12 else
  if p = (2,2) then 36 else if p = (1,3) then 24 else
  if p = (3,0) then 4 else 0

def pedidos (p : ℕ × ℕ) := patrones p * p.1.factorial * 6^p.1

theorem ocho : (∑ p ∈ clases, (pedidos p : ℂ) * peso p) = 8 := by
  norm_num [clases,pedidos,patrones,peso,Nat.factorial]

theorem cuenta (M : Fam → Fam → ℂ) (h : ∀ D ∈ grupo, clase D ∈ clases) :
    coeficiente M 3 = ∑ p ∈ clases, (cantidad p : ℂ) * peso p := by
  have h₁ : coeficiente M 3 = ∑ D ∈ grupo, peso (clase D) :=
    sum_congr rfl fun D hD => termino M hD
  rw [h₁,← sum_fiberwise_of_maps_to' h peso]
  simp only [cantidad,sum_const,nsmul_eq_mul]

theorem recta (h : D ∈ grupo) (ha : a ∈ pares D) :
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ a = .sitio i (D.famP a) ∧
      D.par a = .sitio j (D.famP a) := by
  obtain ⟨hv,hm,hq,_⟩ := datos h
  obtain ⟨ha,h1,h2⟩ := mem_filter.mp ha
  have hp := (mem_filter.mp ha).1
  obtain ⟨hb,_,hne,_⟩ := v_par hv hp
  have hf := (v_ident hv hp (identidad h hp)).1
  cases a with
  | marca => simp [marca_mem,hm] at hp
  | nudo => simp [Puerto.esNudo] at h1
  | sitio i F =>
    have hi := ((sitio_mem D i F).mp hp).1
    cases he : D.par (.sitio i F) with
    | marca => simp [he,marca_mem,hm] at hb
    | nudo => simp [he,Puerto.esNudo] at h2
    | sitio j G =>
      rw [he] at hb hf hne
      have hj := ((sitio_mem D j G).mp hb).1
      have hh : G = F := hf
      subst G
      exact ⟨i,by omega,j,by omega,fun e => hne (by rw [e]),rfl,rfl⟩

theorem noRepiten (h : D ∈ grupo) : Set.InjOn D.famP (pares D) := by
  intro a ha b hb hF
  obtain ⟨i,hi,j,hj,hij,ha',hpa⟩ := recta h ha
  obtain ⟨x,hx,y,hy,hxy,hb',hpb⟩ := recta h hb
  rw [hF] at ha' hpa
  obtain ⟨ha0,hha⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hb0,hhb⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hi₁ := (v_par (datos h).1 ha0).2.1
  have hi₂ := (v_par (datos h).1 hb0).2.1
  rcases (show i = x ∨ j = y ∨ i = y ∨ j = x by omega) with e|e|e|e
  · rw [e] at ha'
    exact ha'.trans hb'.symm
  · rw [e] at hpa
    exact hi₁.symm.trans ((congrArg D.par (hpa.trans hpb.symm)).trans hi₂)
  · rw [e] at ha'
    rw [ha'.trans hpb.symm,hi₂] at hha
    exact (lt_asymm hha hhb).elim
  · rw [e] at hpa
    rw [hb'.trans hpa.symm,hi₁] at hhb
    exact (lt_asymm hha hhb).elim

theorem cuatro (h : D ∈ grupo) : D.m + (pares D).card ≤ 4 := by
  have hd : Disjoint ((range D.m).image D.fam) ((pares D).image D.famP) := by
    apply disjoint_left.mpr
    intro F hf hg
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
    obtain ⟨a,ha,he⟩ := mem_image.mp hg
    obtain ⟨i,hi,_,_,_,ha',_⟩ := recta h ha
    rw [he] at ha'
    obtain ⟨t,ht,hh⟩ := cubre h (mem_range.mp hk) hi
    have hv := (datos h).1
    have hp := (nudo_mem D k t).mpr
      ⟨mem_range.mp hk,lt_of_lt_of_le ht (v_puertos hv (mem_range.mp hk))⟩
    have hn := (mem_filter.mp ha).2.2
    rw [ha'.trans hh.symm,(v_par hv hp).2.1] at hn
    simp [Puerto.esNudo] at hn
  have hc := card_le_univ (((range D.m).image D.fam) ∪ ((pares D).image D.famP))
  rw [card_union_of_disjoint hd,card_image_of_injOn (inyecta h),card_range,
    card_image_of_injOn (noRepiten h)] at hc
  exact hc.trans (by decide)

theorem nueve (h : D ∈ grupo) : 9 ≤ 3 * D.m + 2 * (pares D).card := by
  obtain ⟨hv,hm,hq,_⟩ := datos h
  let sitio := fun i => (D.dirs i).image (Puerto.sitio i)
  let N := ((range D.m) ×ˢ (range 3)).image fun p => D.par (.nudo p.1 p.2)
  have hc : (range 3).biUnion sitio ⊆ N ∪ (pares D ∪ (pares D).image D.par) := by
    intro a ha
    obtain ⟨i,hi,hb'⟩ := mem_biUnion.mp ha
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hb'
    have hp := (sitio_mem D i F).mpr ⟨by rw [hq];exact mem_range.mp hi,hF⟩
    obtain ⟨hb,hr,hne,_⟩ := v_par hv hp
    cases he : D.par (.sitio i F) with
    | marca => simp [he,marca_mem,hm] at hb
    | nudo k t =>
      rw [he] at hb hr
      obtain ⟨hk,ht⟩ := (nudo_mem D k t).mp hb
      rw [(todos h hk).1] at ht
      exact mem_union_left _ (mem_image.mpr ⟨(k,t),mem_product.mpr
        ⟨mem_range.mpr hk,mem_range.mpr ht⟩,hr⟩)
    | sitio j G =>
      rw [he] at hb hr hne
      refine mem_union_right _ ?_
      rcases lt_or_gt_of_ne (show (Puerto.sitio i F).orden ≠ (Puerto.sitio j G).orden from
        fun e => hne (orden_inj e).symm) with ha|ha
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨hp,by rwa [he]⟩,rfl,by rw [he];rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨.sitio j G,mem_filter.mpr
          ⟨mem_filter.mpr ⟨hb,by rwa [hr]⟩,rfl,by rw [hr];rfl⟩,hr⟩)
  have hs : 9 ≤ ((range 3).biUnion sitio).card := by
    rw [card_biUnion]
    · have h₁ : (∑ _i ∈ range 3, (3:ℕ)) = 9 := by norm_num
      rw [← h₁]
      refine sum_le_sum fun i hi => ?_
      unfold sitio
      have hinj : Function.Injective (Puerto.sitio i) := fun _ _ e => (Puerto.sitio.inj e).2
      rw [card_image_of_injective _ hinj]
      have hv' := v_card hv (i:=i) (by rw [hq];exact mem_range.mp hi)
      omega
    · intro i _ j _ hne
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨F,_,rfl⟩ := mem_image.mp hp
      obtain ⟨G,_,he⟩ := mem_image.mp hq
      exact hne (Puerto.sitio.inj he).1.symm
  have hN : N.card ≤ D.m * 3 := by
    unfold N
    refine card_image_le.trans ?_
    rw [card_product,card_range,card_range]
  have hz := (hs.trans (card_le_card hc)).trans (card_union_le _ _)
  have hy := card_union_le (pares D) ((pares D).image D.par)
  have hx : ((pares D).image D.par).card ≤ (pares D).card := card_image_le
  omega

theorem clasifica (D : Diagrama) (h : D ∈ grupo) : clase D ∈ clases := by
  have h₁ := cuatro h
  have h₂ := nueve h
  simp only [clase,clases,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem cierre (M : Fam → Fam → ℂ) (h : ∀ p ∈ clases, cantidad p = pedidos p) :
    coeficiente M 3 = 8 := by
  rw [cuenta M clasifica,← ocho]
  exact sum_congr rfl fun p hp => by rw [h p hp]

/-- Los tres puertos del nudo ordenan las tres incidencias. -/
theorem permuta (h : D ∈ grupo) (hk : k < D.m) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin 3,
      D.par (.nudo k t) = .sitio (σ t) (D.fam k) := by
  have hv := (datos h).1
  have ht (t : Fin 3) := lt_of_lt_of_le t.isLt (v_puertos hv hk)
  have hx (t : Fin 3) : ∃ i : Fin 3, D.par (.nudo k t) = .sitio i (D.fam k) := by
    obtain ⟨i,hi,he⟩ := vecino h hk (ht t)
    exact ⟨⟨i,hi⟩,he⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro t u e
    have ht' (s : Fin 3) := (v_par hv ((nudo_mem D k s).mpr ⟨hk,ht s⟩)).2.1
    have he : D.par (.nudo k t) = D.par (.nudo k u) := by rw [hf,hf,e]
    exact Fin.ext (Puerto.nudo.inj ((ht' t).symm.trans ((congrArg D.par he).trans (ht' u)))).2
  exact ⟨Equiv.ofBijective f hi.bijective_of_finite,hf⟩

theorem deSitio (h : D ∈ grupo) {i : ℕ} {F : Fam} (hp : Puerto.sitio i F ∈ D.Puertos)
    (hs : ∀ k < D.m, D.fam k ≠ F) :
    ∃ j < 3, i ≠ j ∧ D.par (.sitio i F) = .sitio j F := by
  obtain ⟨hv,hm,hq,_⟩ := datos h
  have hf := (v_ident hv hp (identidad h hp)).1
  obtain ⟨hb,_,hne,_⟩ := v_par hv hp
  cases he : D.par (.sitio i F) with
  | marca => simp [he,marca_mem,hm] at hb
  | nudo k t =>
    rw [he] at hb hf
    exact (hs k ((nudo_mem D k t).mp hb).1 hf).elim
  | sitio j G =>
    rw [he] at hb hf hne
    have he' : G = F := hf
    subst G
    have := ((sitio_mem D j F).mp hb).1
    exact ⟨j,by omega,fun e => hne (by rw [e]),rfl⟩

theorem dosExtremos (h : D ∈ grupo) {i j : ℕ} {F : Fam}
    (hi : Puerto.sitio i F ∈ D.Puertos)
    (hs : ∀ k < D.m, D.fam k ≠ F)
    (he : D.par (.sitio i F) = .sitio j F) {l : ℕ}
    (hl : Puerto.sitio l F ∈ D.Puertos) : l = i ∨ l = j := by
  obtain ⟨hv,_,hq,_⟩ := datos h
  obtain ⟨hj,hr,hn,_⟩ := v_par hv hi
  rw [he] at hj hr hn
  have hij : i ≠ j := fun e => hn (by rw [e])
  have hi' := ((sitio_mem D i F).mp hi).1
  have hj' := ((sitio_mem D j F).mp hj).1
  have hl' := ((sitio_mem D l F).mp hl).1
  obtain ⟨u,hu,hlu,he'⟩ := deSitio h hl hs
  have hh := (v_par hv hl).2.1
  rw [he'] at hh
  rcases (show l = i ∨ l = j ∨ u = i ∨ u = j by omega) with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · subst u
    exact Or.inr (Puerto.sitio.inj (hh.symm.trans he)).1
  · subst u
    exact Or.inl (Puerto.sitio.inj (hh.symm.trans hr)).1

theorem unicos {E : Diagrama} (h : D ∈ grupo) (h' : E ∈ grupo)
    (hd : ∀ i < 3, D.dirs i = E.dirs i) (hm : D.m = E.m)
    (hf : ∀ k < D.m, D.fam k = E.fam k)
    (hn : ∀ k < D.m, ∀ t < 3, D.par (.nudo k t) = E.par (.nudo k t)) : D = E := by
  obtain ⟨hv,h0,hq,_⟩ := datos h
  obtain ⟨hv',h0',hq',_⟩ := datos h'
  have hd' : D.dirs = E.dirs := by
    funext i
    by_cases hi : i < 3
    · exact hd i hi
    exact (v_dirs hv (i:=i) (by omega)).trans (v_dirs hv' (i:=i) (by omega)).symm
  have hf' : D.fam = E.fam := by
    funext k
    by_cases hk : k < D.m
    · exact hf k hk
    exact (v_norm hv (κ:=k) (by omega)).2.trans (v_norm hv' (κ:=k) (by omega)).2.symm
  have ht' : D.puertos = E.puertos := by
    funext k
    by_cases hk : k < D.m
    · exact (todos h hk).1.trans (todos h' (by rwa [← hm] : k < E.m)).1.symm
    exact (v_norm hv (κ:=k) (by omega)).1.trans (v_norm hv' (κ:=k) (by omega)).1.symm
  have hp : D.Puertos = E.Puertos := by
    ext p
    cases p <;> simp [sitio_mem,nudo_mem,marca_mem,hm,h0,h0',hq,hq',hd',ht']
  refine Diagrama.ext (hq.trans hq'.symm) hd' hm hf' ht' (h0.trans h0'.symm) ?_ ?_
  · funext p
    by_cases ha : p ∈ D.Puertos
    · have hb : p ∈ E.Puertos := by rwa [← hp]
      cases p with
      | marca => simp [marca_mem,h0] at ha
      | nudo k t =>
        obtain ⟨hk,ht⟩ := (nudo_mem D k t).mp ha
        exact hn k hk t (by rwa [← (todos h hk).1])
      | sitio i F =>
        by_cases he : ∃ k < D.m, D.fam k = F
        · obtain ⟨k,hk,rfl⟩ := he
          have hi := ((sitio_mem D i _).mp ha).1
          obtain ⟨t,ht,he⟩ := cubre h hk (i:=i) (by omega)
          have hd₀ := (nudo_mem D k t).mpr ⟨hk,by rwa [(todos h hk).1]⟩
          have he₀ : Puerto.nudo k t ∈ E.Puertos := by rwa [← hp]
          have h₁ := (v_par hv hd₀).2.1
          have h₂ := (v_par hv' he₀).2.1
          rw [← hn k hk t ht,he] at h₂
          rw [he] at h₁
          exact h₁.trans h₂.symm
        push_neg at he
        have he' : ∀ k < E.m, E.fam k ≠ F := by rwa [← hm,← hf']
        obtain ⟨j,_,_,hj⟩ := deSitio h ha he
        obtain ⟨l,_,hl,hl'⟩ := deSitio h' hb he'
        have h₁ := (v_par hv' hb).1
        rw [hl',← hp] at h₁
        have heq := (dosExtremos h ha he hj h₁).resolve_left (Ne.symm hl)
        rw [hj,hl',heq]
    · exact (v_fuera hv ha).1.trans (v_fuera hv' (by rwa [← hp] : p ∉ E.Puertos)).1.symm
  · funext p
    by_cases ha : p ∈ D.Puertos
    · exact (identidad h ha).trans (identidad h' (by rwa [← hp] : p ∈ E.Puertos)).symm
    exact (v_fuera hv ha).2.trans (v_fuera hv' (by rwa [← hp] : p ∉ E.Puertos)).2.symm

def Perfil := Fin 3 → Finset Fam
def llenas (I : Perfil) := univ.filter fun F => ∀ i, F ∈ I i
def realiza (I : Perfil) := grupo.filter fun D => ∀ i : Fin 3, D.dirs i = I i

variable {I : Perfil}

theorem completas (h : D ∈ realiza I) :
    (range D.m).image D.fam = llenas I := by
  obtain ⟨hd,hi⟩ := mem_filter.mp h
  obtain ⟨hv,_,hq,_⟩ := datos hd
  ext F
  simp only [llenas,mem_filter,mem_univ,true_and]
  constructor
  · intro he i
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    obtain ⟨t,ht,hp⟩ := cubre hd (mem_range.mp hk) i.isLt
    have hm := (v_par hv ((nudo_mem D k t).mpr ⟨mem_range.mp hk,by rwa [(todos hd (mem_range.mp hk)).1]⟩)).1
    rw [hp] at hm
    rw [← hi]
    exact ((sitio_mem D i _).mp hm).2
  · intro he
    by_contra hn
    have hs : ∀ k < D.m, D.fam k ≠ F :=
      fun k hk e => hn (mem_image.mpr ⟨k,mem_range.mpr hk,e⟩)
    have hm (i : ℕ) (h : i < 3) : Puerto.sitio i F ∈ D.Puertos := by
      refine (sitio_mem D i F).mpr ⟨by omega,?_⟩
      rw [show D.dirs i = I ⟨i,h⟩ from hi ⟨i,h⟩]
      exact he _
    obtain ⟨j,_,_,hj⟩ := deSitio hd (hm 0 (by decide)) hs
    have h₁ := dosExtremos hd (hm 0 (by decide)) hs hj (hm 1 (by decide))
    have h₂ := dosExtremos hd (hm 0 (by decide)) hs hj (hm 2 (by decide))
    omega

theorem numero (h : D ∈ realiza I) : D.m = (llenas I).card := by
  rw [← completas h,card_image_of_injOn (inyecta (mem_filter.mp h).1),card_range]

def numera (I : Perfil) : ↥(llenas I) ≃ Fin (llenas I).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

theorem dentro (h : D ∈ realiza I) (k : Fin (llenas I).card) : (k:ℕ) < D.m :=
  by rw [numero h]; exact k.isLt

def etiqueta (h : D ∈ realiza I) (k : Fin (llenas I).card) : Fin (llenas I).card :=
  numera I ⟨D.fam k,by
    have he : D.fam k ∈ (range D.m).image D.fam :=
      mem_image_of_mem _ (mem_range.mpr (dentro h k))
    rwa [completas h] at he⟩

theorem etiquetaIny (h : D ∈ realiza I) : Function.Injective (etiqueta h) := by
  intro a b e
  unfold etiqueta at e
  have he : D.fam a = D.fam b := congrArg (fun F : ↥(llenas I) => F.val) ((numera I).injective e)
  exact Fin.ext (inyecta (mem_filter.mp h).1 (mem_range.mpr (dentro h a))
    (mem_range.mpr (dentro h b)) he)

def orden (h : D ∈ realiza I) : Equiv.Perm (Fin (llenas I).card) :=
  Equiv.ofBijective (etiqueta h) (etiquetaIny h).bijective_of_finite

def ordenPuerto (h : D ∈ realiza I) (k : Fin (llenas I).card) : Equiv.Perm (Fin 3) :=
  (permuta (mem_filter.mp h).1 (dentro h k)).choose

def codigo (I : Perfil) (a : ↥(realiza I)) :
    Equiv.Perm (Fin (llenas I).card) × (Fin (llenas I).card → Equiv.Perm (Fin 3)) :=
  (orden a.property,ordenPuerto a.property)

theorem determina (I : Perfil) : Function.Injective (codigo I) := by
  rintro ⟨D,h⟩ ⟨E,h'⟩ he
  change (orden h,ordenPuerto h) = (orden h',ordenPuerto h') at he
  have hm := (numero h).trans (numero h').symm
  have hd := (mem_filter.mp h).1
  have hd' := (mem_filter.mp h').1
  have hf (k : Fin (llenas I).card) : D.fam k = E.fam k := by
    have ht : etiqueta h k = etiqueta h' k :=
      congrArg (fun σ : Equiv.Perm (Fin (llenas I).card) => σ k) (Prod.mk.inj he).1
    unfold etiqueta at ht
    exact congrArg (fun F : ↥(llenas I) => F.val) ((numera I).injective ht)
  apply Subtype.ext
  refine unicos hd hd' ?_ hm ?_ ?_
  · intro i hi
    exact ((mem_filter.mp h).2 ⟨i,hi⟩).trans ((mem_filter.mp h').2 ⟨i,hi⟩).symm
  · intro k hk
    exact hf ⟨k,by rwa [← numero h]⟩
  · intro k hk t ht
    let j : Fin (llenas I).card := ⟨k,by rwa [← numero h]⟩
    let u : Fin 3 := ⟨t,ht⟩
    have hp : ordenPuerto h j = ordenPuerto h' j := congrFun (Prod.mk.inj he).2 j
    have h₁ : D.par (.nudo k t) = .sitio (ordenPuerto h j u) (D.fam j) :=
      (permuta hd (dentro h j)).choose_spec u
    have h₂ : E.par (.nudo k t) = .sitio (ordenPuerto h' j u) (E.fam j) :=
      (permuta hd' (dentro h' j)).choose_spec u
    rw [h₁,h₂,hp,hf]

theorem multiplicidad (I : Perfil) :
    (realiza I).card ≤ (llenas I).card.factorial * 6^(llenas I).card := by
  have he := Fintype.card_le_of_injective _ (determina I)
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,show Nat.factorial 3 = 6 by decide] using he


def vista (D : Diagrama) : Perfil := fun i => D.dirs i

def sector (p : ℕ × ℕ) := grupo.filter fun D => clase D = p
def perfiles (p : ℕ × ℕ) := (sector p).image vista
def fibra (p : ℕ × ℕ) (I : Perfil) := (sector p).filter fun D => vista D = I

theorem desglosa (p : ℕ × ℕ) :
    cantidad p = ∑ I ∈ perfiles p, (fibra p I).card := by
  have hf (D) (h : D ∈ sector p) : vista D ∈ perfiles p := mem_image_of_mem _ h
  have hc := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  change (sector p).card = _
  simpa only [fibra,sum_const,smul_eq_mul,mul_one] using hc.symm

theorem porPerfil {p : ℕ × ℕ} (h : I ∈ perfiles p) :
    (fibra p I).card ≤ p.1.factorial * 6^p.1 := by
  have hs : fibra p I ⊆ realiza I := by
    intro D hD
    obtain ⟨hp,he⟩ := mem_filter.mp hD
    refine mem_filter.mpr ⟨(mem_filter.mp hp).1,?_⟩
    rw [← he]
    exact fun _ => rfl
  obtain ⟨D,hD,he⟩ := mem_image.mp h
  have hr : D ∈ realiza I := hs (mem_filter.mpr ⟨hD,he⟩)
  have hm : D.m = p.1 := congrArg Prod.fst (mem_filter.mp hD).2
  have hu := multiplicidad I
  rw [← numero hr,hm] at hu
  exact (card_le_card hs).trans hu

theorem cota (p : ℕ × ℕ) :
    cantidad p ≤ (perfiles p).card * p.1.factorial * 6^p.1 := by
  rw [desglosa,mul_assoc]
  have h : (∑ I ∈ perfiles p, (fibra p I).card) ≤
      ∑ _I ∈ perfiles p, p.1.factorial * 6^p.1 :=
    sum_le_sum (fun _ hi => porPerfil hi)
  simpa only [sum_const,smul_eq_mul] using h


def omite (S : Finset Fam) : Option Fam :=
  if Fam.R ∉ S then some .R else if Fam.C ∉ S then some .C else
    if Fam.D ∉ S then some .D else if Fam.A ∉ S then some .A else none

def repone : Option Fam → Finset Fam
  | none => univ
  | some F => univ.erase F

theorem reponeOmite (S : Finset Fam) (h : 3 ≤ S.card) : repone (omite S) = S := by
  have hn : (univ : Finset Fam).card = 4 := by decide
  have hs : S ⊆ univ := subset_univ _
  have hc : (univ \ S).card ≤ 1 := by rw [Finset.card_sdiff hs,hn];omega
  by_cases he : (univ \ S).card = 0
  · rw [Finset.card_sdiff hs] at he
    have hw := eq_of_subset_of_card_le hs (by omega)
    rw [hw]
    simp [omite,repone]
  obtain ⟨F,hF⟩ := card_eq_one.mp (show (univ \ S).card = 1 by omega)
  have hh : S = univ.erase F := by
    ext G
    have hm : G ∈ univ \ S ↔ G ∈ ({F} : Finset Fam) := by rw [hF]
    simp only [mem_sdiff,mem_univ,true_and,mem_singleton] at hm
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨fun hg e => (hm.mpr e) hg,fun hg => by by_contra h';exact hg (hm.mp h')⟩
  rw [hh]
  cases F <;> decide

def ausencias (I : Perfil) : Fin 3 → Option Fam := fun i => omite (I i)

def direcciones (f : Fin 3 → Option Fam) : Perfil := fun i => repone (f i)

theorem recupera {p : ℕ × ℕ} (h : I ∈ perfiles p) : direcciones (ausencias I) = I := by
  obtain ⟨D,hD,rfl⟩ := mem_image.mp h
  obtain ⟨hv,_,hq,_⟩ := datos (mem_filter.mp hD).1
  funext i
  have hc := v_card hv (i:=i.val) (by rw [hq];exact i.isLt)
  exact reponeOmite (D.dirs i) (by omega)

theorem inyeccion (p : ℕ × ℕ) : Set.InjOn ausencias (perfiles p) := by
  intro I hi J hj he
  exact (recupera hi).symm.trans ((congrArg direcciones he).trans (recupera hj))


def medias (I : Perfil) := univ.filter fun F => (∃ i, F ∈ I i) ∧ F ∉ llenas I

theorem intermedias (h : D ∈ realiza I) : (pares D).image D.famP = medias I := by
  obtain ⟨hd,hi⟩ := mem_filter.mp h
  obtain ⟨hv,_,hq,_⟩ := datos hd
  ext F
  simp only [medias,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨i,hij,_,_,_,ha',_⟩ := recta hd ha
    have hp := (mem_filter.mp (mem_filter.mp ha).1).1
    rw [ha'] at hp
    refine ⟨⟨⟨i,hij⟩,?_⟩,?_⟩
    · rw [← hi]
      exact ((sitio_mem D i _).mp hp).2
    rw [← completas h]
    intro ht
    obtain ⟨k,hk,hk'⟩ := mem_image.mp ht
    obtain ⟨t,ht,hh⟩ := cubre hd (mem_range.mp hk) hij
    rw [hk'] at hh
    have hb := (nudo_mem D k t).mpr
      ⟨mem_range.mp hk,lt_of_lt_of_le ht (v_puertos hv (mem_range.mp hk))⟩
    have hn := (mem_filter.mp ha).2.2
    rw [ha'.trans hh.symm,(v_par hv hb).2.1] at hn
    simp [Puerto.esNudo] at hn
  · rintro ⟨⟨i,hi'⟩,hn⟩
    rw [← completas h] at hn
    have hs : ∀ k < D.m, D.fam k ≠ F :=
      fun k hk e => hn (mem_image.mpr ⟨k,mem_range.mpr hk,e⟩)
    have hp := (sitio_mem D i.val F).mpr ⟨by rw [hq];exact i.isLt,by rwa [hi]⟩
    obtain ⟨j,_,_,he⟩ := deSitio hd hp hs
    obtain ⟨hb,hr,hne,_⟩ := v_par hv hp
    rw [he] at hb hr hne
    rcases lt_or_gt_of_ne (show (Puerto.sitio i.val F).orden ≠ (Puerto.sitio j F).orden from
      fun e => hne (orden_inj e).symm) with ha|ha
    · exact mem_image.mpr ⟨.sitio i.val F,mem_filter.mpr
        ⟨mem_filter.mpr ⟨hp,by rwa [he]⟩,rfl,by rw [he];rfl⟩,rfl⟩
    · exact mem_image.mpr ⟨.sitio j F,mem_filter.mpr
        ⟨mem_filter.mpr ⟨hb,by rwa [hr]⟩,rfl,by rw [hr];rfl⟩,rfl⟩

theorem indice (h : D ∈ realiza I) :
    clase D = ((llenas I).card,(medias I).card) := by
  rw [clase,numero h,← intermedias h,card_image_of_injOn (noRepiten (mem_filter.mp h).1)]

abbrev dobles (I : Perfil) := ∀ F ∈ medias I, ∃ i j : Fin 3, i ≠ j ∧ F ∈ I i ∧ F ∈ I j

theorem tieneDos (h : D ∈ realiza I) : dobles I := by
  intro F hF
  rw [← intermedias h] at hF
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hF
  obtain ⟨hd,hi⟩ := mem_filter.mp h
  obtain ⟨i,hi',j,hj,hne,he,he'⟩ := recta hd ha
  have hp := (mem_filter.mp (mem_filter.mp ha).1).1
  have hb := (v_par (datos hd).1 hp).1
  rw [he] at hp
  rw [he'] at hb
  refine ⟨⟨i,hi'⟩,⟨j,hj⟩,fun e => hne (congrArg Fin.val e),?_⟩
  rw [← hi,← hi]
  exact ⟨((sitio_mem D i _).mp hp).2,((sitio_mem D j _).mp hb).2⟩

def opciones (p : ℕ × ℕ) :=
  (univ : Finset (Fin 3 → Option Fam)).filter fun f =>
    ((llenas (direcciones f)).card,(medias (direcciones f)).card) = p ∧
      dobles (direcciones f)

theorem admisibles (p : ℕ × ℕ) : (perfiles p).image ausencias ⊆ opciones p := by
  intro f hf
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hf
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [recupera hi]
  obtain ⟨D,hD,he⟩ := mem_image.mp hi
  obtain ⟨h₀,hp⟩ := mem_filter.mp hD
  have hh : D ∈ realiza I := mem_filter.mpr ⟨h₀,by rw [← he];exact fun _ => rfl⟩
  exact ⟨(indice hh).symm.trans hp,tieneDos hh⟩

theorem cotaFinita (p : ℕ × ℕ) :
    cantidad p ≤ (opciones p).card * p.1.factorial * 6^p.1 := by
  have hc := card_le_card (admisibles p)
  rw [card_image_of_injOn (inyeccion p)] at hc
  exact (cota p).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

end Trabajo
end
end ReinasEnlace.Tres
