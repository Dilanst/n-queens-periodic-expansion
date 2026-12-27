import ReinasTransferencias

/-! Contracción del cúbico marcado sin sitios. El par de la marca
con el nudo sólo puede ser de identidad si sus familias coinciden.
El campo se suma en los dos ejes, admitiendo su intercambio. -/
namespace ReinasContraccion.Marcada
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia
open ReinasRecorte hiding orienta
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica
open ReinasMascara (cuatro cardCuatro encuentro)
open ReinasRetorno.Marca (masaEje masas ordinarios formaSinSitio)
open ReinasFisica.Ordinarios (natural par)
open ReinasMetas.Puertos (buenas llaves arma cubo x)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2500

variable {D : Diagrama} {T : Tablero}
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

theorem catalogoCubo (T : Tablero) :
    ReinasTerna.Puerto.sinSitio T = buenas.image arma := by
  ext D
  constructor
  · intro hd
    obtain ⟨h,h3⟩ := formaSinSitio hd
    obtain ⟨G,hg⟩ := Option.ne_none_iff_exists'.mp h.marca
    have hp := ReinasRetorno.Marca.marcada h.marca
    obtain ⟨hv,_,hn,_⟩ := v_par h.valida hp
    obtain ⟨i,hi⟩ := ReinasRetorno.Marca.deNudo h hv hn
    have ht : i < 3 := by
      rw [hi] at hv
      rw [← h3]
      exact ((nudo_mem ..).mp hv).2
    have hu := h.valida.2.2.2.2.1 _ hg
    have he : D.tipo .marca = .identidad → D.fam 0 = G := by
      intro ha
      have hh := (v_ident h.valida hp ha).1
      simpa [hi,Diagrama.famP,hg] using hh
    refine mem_image.mpr ⟨(⟨i,ht⟩,D.fam 0,G,D.tipo .marca),mem_filter.mpr ⟨?_,he⟩,
      (ReinasMetas.Puertos.completo ⟨i,ht⟩ G h.valida h.cero h.uno h3 hg hi).symm⟩
    cases hh : D.tipo .marca <;> simp [llaves,hu]
  intro hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  obtain ⟨hv,hc,hm,hj⟩ := ReinasMetas.Puertos.realizado hu
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨((sumasFinitas 1 T).2.choose_spec.1 _).mpr
    ⟨hv,hc,hm,hj⟩,.inl ⟨rfl,rfl,rfl⟩⟩,rfl⟩

theorem porFamilia {l : Linea} (hl : l ∈ soporte n L) (G : Fam) :
    let T := (Balance.motor Y).T
    masaEje (T.lineas G) G (soporte n R) (soporte n C) s l =
      par (natural G) (natural l.1) := by
  intro T
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  apply mul_left_cancel₀ hs
  have he (k) (hk : k ∈ T.lineas G) :
      (s:ℂ) * Ordinarios.nucleo Y (G,k) l = par (natural G) (natural l.1) :=
    (Ordinarios.escala Y _ _).trans (Ordinarios.canonico Y
      ((Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (G,k)).mp hk) hl)
  rw [← ReinasRetorno.Marca.sumaEje,mul_sum]
  change (∑ k ∈ T.lineas G, (s:ℂ) * Ordinarios.nucleo Y (G,k) l) = _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  by_cases hf : Extremos.eje G
  · rw [show (T.lineas G).card = s from Ordinarios.tamEje Y G hf]
  have h' : G ≠ .R ∧ G ≠ .C := not_or.mp hf
  simp [natural,h'.1,h'.2,par]

def peso (G F : Fam) (a : Tipo) : ℂ :=
  if a = .identidad then 1 else -par (natural G) (natural F)

def cargos : Finset (Fam × Tipo) :=
  ({Fam.R,Fam.C} : Finset Fam) ×ˢ ({Tipo.campo,Tipo.identidad} : Finset Tipo)

def mide (F : Fam) : ℂ := if F = .R ∨ F = .C then 1/2 else 0

theorem agrupa (F : Fam) :
    (∑ u ∈ cargos, if (u.2 = .identidad → F = u.1) then peso u.1 F u.2 else 0) =
    mide F := by
  simp only [cargos,sum_product,sum_insert (by simp : Fam.R ∉ ({Fam.C} : Finset Fam)),
    sum_insert (by simp : Tipo.campo ∉ ({Tipo.identidad} : Finset Tipo)),sum_singleton]
  cases F <;> simp [peso,natural,par,mide,show Fam.R ≠ Fam.C by decide,show Fam.C ≠ Fam.R by decide,
    show Fam.D ≠ Fam.C by decide,show Fam.D ≠ Fam.R by decide,
    show Fam.A ≠ Fam.C by decide,show Fam.A ≠ Fam.R by decide,
    show true ≠ false by decide,show false ≠ true by decide] <;> norm_num

theorem porCubo {i : ℕ} (hi : i ∈ L) (t : Fin 3) (F : Fam) :
    (∑ u ∈ cargos, if (u.2 = .identidad → F = u.1) then
      ReinasTransferencias.Marca.linea Y (cubo t F u.1 u.2) i else 0) =
      if (nombre n i).1 = F then mide F else 0 := by
  have hl := (ReinasMetas.Exterior.pertenece n i L).mpr hi
  by_cases he : (nombre n i).1 = F
  · rw [if_pos he,← agrupa]
    refine sum_congr rfl fun u _ => ?_
    have ht := (ReinasMetas.Puertos.tablas t F u.1 u.2).2.2.2.2.1
    have hx := porFamilia Y hl u.1
    rw [he] at hx
    rw [ReinasTransferencias.Marca.linea,ht]
    simp only [cubo,he,Diagrama.lineasMarca,Option.getD_some,if_true,hx,peso]
  rw [if_neg he]
  exact sum_eq_zero fun _ _ => by simp [ReinasTransferencias.Marca.linea,cubo,he]

theorem precio {i : ℕ} (hi : i ∈ L) :
    ReinasTransferencias.Marca.precio Y i = 3 * mide (nombre n i).1 := by
  rw [ReinasTransferencias.Marca.precio,catalogoCubo,
    sum_image ReinasMetas.Puertos.inyectiva.injOn,buenas,sum_filter]
  change (∑ u ∈ (univ : Finset (Fin 3)) ×ˢ (univ : Finset Fam) ×ˢ cargos,
    if (u.2.2.2 = .identidad → u.2.1 = u.2.2.1) then
      ReinasTransferencias.Marca.linea Y (arma u) i else 0) = _
  rw [sum_product]
  have ht (t : Fin 3) : (∑ u ∈ (univ : Finset Fam) ×ˢ cargos,
      if (u.2.2 = .identidad → u.1 = u.2.1) then
        ReinasTransferencias.Marca.linea Y (arma (t,u)) i else 0) = mide (nombre n i).1 := by
    rw [sum_product]
    exact (sum_congr rfl (fun F _ => porCubo Y hi t F)).trans (by simp)
  rw [sum_congr rfl (fun t _ => ht t),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

def lista (T : Tablero) := (ReinasTerna.Puerto.ordinarios T).filter ReinasTerna.Puerto.apto

def grupo (j : ℕ) := (lista Ordinarios.referencia).filter fun D => D.q = j

def factor (D : Diagrama) : ℂ :=
  ((1 / ((D.q.factorial : ℝ)*D.m.factorial) : ℝ) : ℂ) *
    (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * (1/2) : ℝ) : ℂ)

def cargo (D : Diagrama) : ℂ :=
  factor D * ReinasRetorno.Marca.signo D *
    peso (D.marca.getD .R) (D.famP (D.par .marca)) (D.tipo .marca) *
    ∏ p ∈ D.primeros.erase (ReinasTerna.Puerto.primero D), Ordinarios.signo D p

def importe (j : ℕ) := ∑ D ∈ grupo j, cargo D

theorem porEje {i : ℕ} (hi : i ∈ L) :
    ReinasTransferencias.Marca.precio Y i =
      (3/2:ℂ) * ((if i ∈ ejesF n L then 1 else 0) + (if i ∈ ejesC n L then 1 else 0)) := by
  have he := (ReinasMetas.Exterior.pertenece n i L).mpr hi
  have hF := (ReinasMetas.Exterior.pertenece n i (ejesF n L)).symm.trans (Extremos.filaSoporte he)
  have hC := (ReinasMetas.Exterior.pertenece n i (ejesC n L)).symm.trans (Extremos.columnaSoporte he)
  simp only [precio Y hi,hF,hC]
  cases (nombre n i).1 <;> simp [mide,show Fam.R ≠ Fam.C by decide,show Fam.C ≠ Fam.R by decide,
    show Fam.D ≠ Fam.C by decide,show Fam.D ≠ Fam.R by decide,
    show Fam.A ≠ Fam.C by decide,show Fam.A ≠ Fam.R by decide,
    show true ≠ false by decide,show false ≠ true by decide] <;> norm_num

theorem porEjes {X : Finset ℕ} (hx : X ⊆ L) :
    (∑ i ∈ X, ReinasTransferencias.Marca.precio Y i) =
      (3/2:ℂ) * ((X ∩ ejesF n L).card + ((X ∩ ejesC n L).card:ℂ)) := by
  rw [sum_congr rfl (fun _ hi => porEje Y (hx hi)),← mul_sum,sum_add_distrib,← sum_filter,← sum_filter]
  simp [filter_mem_eq_inter]

theorem dosEjes {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n U) L)
    (he : e ∈ fibrasFila (catalogo n U) L) (hj : 2 ≤ (a ∩ e).card) :
    ∑ i ∈ a ∩ e, ReinasTransferencias.Marca.precio Y i = 3 := by
  have hA := card_le_card (inter_subset_left : a ∩ e ⊆ a)
  have hE := card_le_card (inter_subset_right : a ∩ e ⊆ e)
  have hx : a ∩ e ⊆ L := inter_subset_left.trans (mem_filter.mp ha).2
  have par {i j : ℕ} (hi : i ∈ ejesF n L) (hj : j ∈ ejesC n L)
      (hh : a ∩ e = {i,j}) :
      ∑ k ∈ a ∩ e, ReinasTransferencias.Marca.precio Y k = 3 := by
    have hd := separacion n L
    have h₁ := disjoint_left.mp hd hi
    have h₂ := disjoint_right.mp hd hj
    have hn : i ≠ j := by rintro rfl;contradiction
    have h₃ : i ∈ L := (enFilas.mp hi).1
    have h₄ : j ∈ L := (enColumnas.mp hj).1
    rw [hh,sum_insert (by simp [hn]),sum_singleton,porEje Y h₃,porEje Y h₄]
    norm_num [hi,hj,h₁,h₂]
  rcases Peso.clasifica ha with ⟨i,j,rfl⟩|h|⟨i,hi,j,hj',rfl⟩
  · rcases Peso.clasifica he with ⟨u,v,rfl⟩|h|⟨u,hu,v,hv,rfl⟩
    · have hxy : (i,j) = (u,v) := by
        by_contra hn
        have := encuentro i j u v hn
        omega
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      obtain ⟨hf,hc⟩ := cortesCuatro (show cuatro i j ⊆ L from (mem_filter.mp ha).2)
      rw [porEjes Y hx,inter_self,hf,hc]
      norm_num
    · omega
    exact par hu hv (eq_of_subset_of_card_le inter_subset_right
      (by have := card_insert_le u ({v} : Finset ℕ); rw [card_singleton] at this;omega))
  · omega
  exact par hi hj' (eq_of_subset_of_card_le inter_subset_left
    (by have := card_insert_le i ({j} : Finset ℕ);rw [card_singleton] at this;omega))

theorem defecto {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n U) L)
    (he : e ∈ fibrasFila (catalogo n U) L) :
    ReinasTransferencias.Marca.defecto Y a e = 0 := by
  unfold ReinasTransferencias.Marca.defecto
  by_cases hj : 2 ≤ (a ∩ e).card
  · simp [dosEjes Y ha he hj]
  simp [show (a ∩ e).card - 1 = 0 by omega]

theorem porAncho (j : ℕ) : ReinasTransferencias.Marca.porAncho Y j = 0 := by
  exact sum_eq_zero fun _ ha => sum_eq_zero fun _ he => by simp [defecto Y ha he]

theorem simplifica : ReinasTransferencias.Fila.marcada Y ↔
    ((2*r:ℝ):ℂ)^2 * (s:ℂ) * ordinarios Y = 0 := by
  rw [ReinasTransferencias.Fila.marcada,porAncho,porAncho]
  constructor
  · intro h; linear_combination (1/6)*h
  · intro h; linear_combination 6*h

open ReinasTerna.Puerto (primero entrada orienta)
open ReinasRetorno.Marca (indices lineas)

variable {u : Fin n × Fin n}

theorem universal (T : Tablero) : lista T = lista Ordinarios.referencia := by
  ext d
  simp only [lista,ReinasTerna.Puerto.ordinarios,ReinasTerna.Puerto.lista,mem_filter,
    (sumasFinitas 1 T).2.choose_spec.1,(sumasFinitas 1 Ordinarios.referencia).2.choose_spec.1]

theorem partida (h : D ∈ lista T) :
    D.Valido ∧ D.marca ≠ none ∧ ReinasTerna.Puerto.apto D ∧
      0 < D.q ∧ Nudos.lista D := by
  obtain ⟨h,ha⟩ := mem_filter.mp h
  obtain ⟨h,hq⟩ := mem_filter.mp h
  obtain ⟨h,hl⟩ := mem_filter.mp h
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 T).2.choose_spec.1 D).mp h
  exact ⟨hv,hm,ha,hq,hl⟩

theorem completa :
    ∑ D ∈ lista Ordinarios.referencia, cargo D = importe 1 + importe 2 := by
  let I := lista Ordinarios.referencia
  have he : I.filter (fun D => D.q = 2) = I.filter (fun D => ¬D.q = 1) := by
    refine filter_congr fun D hd => ?_
    obtain ⟨hv,hm,ha,hq,_⟩ := partida hd
    have := ReinasTerna.Puerto.cantidad hv hm ha.2.1
    omega
  rw [importe,importe,grupo,grupo,he,sum_filter_add_sum_filter_not]

theorem oblicua {F G : Fam} (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L)
    (hne : F ≠ G) (he : ¬(Extremos.eje F ∧ Extremos.eje G)) :
    UnSitio.H Y (Ordinarios.sitio u F) (Ordinarios.sitio u G) = ReinasRetorno.Marca.sitio Y u := by
  have hf : Ordinarios.sitio u F ∈ soporte n (cuatro u.1 u.2) := UnSitio.enCasilla s L u F
  have hg : Ordinarios.sitio u G ∈ soporte n (cuatro u.1 u.2) := UnSitio.enCasilla s L u G
  have hn : Ordinarios.sitio u F ≠ Ordinarios.sitio u G := mt (ReinasEtiquetas.Ejes.misma u F G).mp hne
  rw [UnSitio.margen,sum_eq_single_of_mem _ hu]
  · rw [UnSitio.indicador,if_pos ⟨hf,hg,hn⟩,one_mul,ReinasRetorno.Marca.sitio,if_pos hu]
    rfl
  intro a ha h
  rw [UnSitio.comun a hf hg]
  suffices hh : UnSitio.indicador n (cuatro u.1 u.2 ∩ a)
      (Ordinarios.sitio u F) (Ordinarios.sitio u G) = 0 by rw [hh,zero_mul]
  rcases Peso.clasifica ha with ⟨i,j,rfl⟩|hl|⟨i,hi,j,hj,rfl⟩
  · have hu' : (u.1,u.2) ≠ (i,j) := by
      intro hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
      contradiction
    exact UnSitio.escaso (encuentro _ _ _ _ hu') _ _ _
  · exact UnSitio.escaso ((card_le_card inter_subset_right).trans hl) _ _ _
  apply if_neg
  rintro ⟨hF,hG,_⟩
  have eje (P : Fam) (hp : Ordinarios.sitio u P ∈ soporte n (cuatro u.1 u.2 ∩ {i,j})) :
      Extremos.eje P := by
    have hm := ReinasMetas.Exterior.restringe n inter_subset_right hp
    obtain ⟨k,hk,hk'⟩ := mem_image.mp hm
    have hk'' : (nombre n k).1 = P := congrArg Prod.fst hk'
    rw [← hk'']
    rcases mem_insert.mp hk with hki|hk
    · subst k
      exact Or.inl ((Extremos.filaSoporte
        ((ReinasMetas.Exterior.pertenece n i L).mpr (enFilas.mp hi).1)).mp
        ((ReinasMetas.Exterior.pertenece n i _).mpr hi))
    have hkj := mem_singleton.mp hk
    subst k
    exact Or.inr ((Extremos.columnaSoporte
      ((ReinasMetas.Exterior.pertenece n j L).mpr (enColumnas.mp hj).1)).mp
      ((ReinasMetas.Exterior.pertenece n j _).mpr hj))
  exact he ⟨eje F hF,eje G hG⟩

theorem fijado (s : ℕ) (L : Finset ℕ) (u : Fin n × Fin n) {a : Puerto} (hp : a ∈ D.Puertos)
    (ha : a ≠ .marca) :
    let T := tablero n s L
    D.lineaP T (fun _ => u) (indices (T:=T) D u) 0 a = Ordinarios.sitio u (D.famP a) := by
  cases a with
  | marca => contradiction
  | sitio i F =>
    simp only [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp hp).1]
    rfl
  | nudo k t =>
    simp only [Diagrama.lineaP,dif_pos ((nudo_mem _ _ _).mp hp).1]
    rfl

theorem precioFactor (hm : D.marca ≠ none) :
    (s:ℂ) * Paralelas.factor (Balance.motor Y).T D = factor D := by
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  rw [Paralelas.factor,Diagrama.pesoMarca,if_pos ((marca_mem D).mp (ReinasRetorno.Marca.marcada hm)),
    show (Balance.motor Y).T.s = (s:ℝ) by rfl,factor]
  push_cast
  have hx : (s:ℂ) * (1/(2*s)) = 1/2 := by field_simp;ring
  rw [mul_left_comm (s:ℂ),mul_left_comm (s:ℂ),hx]

def titular (D : Diagrama) := peso (D.marca.getD .R) (D.famP (D.par .marca)) (D.tipo .marca)

theorem cabeza (hv : D.Valido) (hm : D.marca ≠ none)
    (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) :
    let T := (Balance.motor Y).T
    ReinasRetorno.Marca.cabeza T D (soporte n R) (soporte n C) s
      (D.lineaP T (fun _ => u) (indices (T:=T) D u) 0 (D.par .marca)) =
      ReinasRetorno.Marca.signo D * titular D := by
  intro T
  have hp := ReinasRetorno.Marca.marcada hm
  obtain ⟨hq,_,hn,_⟩ := v_par hv hp
  obtain ⟨G,hg⟩ := Option.ne_none_iff_exists'.mp hm
  have hl := Ordinarios.vive Y hu (D.famP (D.par .marca))
  have hx : D.lineasMarca T = T.lineas G := by simp [Diagrama.lineasMarca,hg]
  have he : D.marca.getD .R = G := by simp [hg]
  have hx' : D.lineaP T (fun _ => u) (indices (T:=T) D u) 0 (D.par .marca) =
      Ordinarios.sitio u (D.famP (D.par .marca)) := fijado s L u hq hn
  dsimp only [ReinasRetorno.Marca.cabeza,titular,peso]
  rw [hx',he,hx]
  cases ht : D.tipo .marca with
  | campo =>
    have hz : masaEje (T.lineas G) G (soporte n R) (soporte n C) s
        (Ordinarios.sitio u (D.famP (D.par .marca))) =
        par (natural G) (natural (D.famP (D.par .marca))) := porFamilia Y hl G
    simp only [reduceCtorEq,if_false,hz]
  | identidad =>
    have hf : D.famP (D.par .marca) = G := (v_ident hv hp ht).1.trans he
    have hL := (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L)
      (Ordinarios.sitio u (D.famP (D.par .marca)))).mpr hl
    change (Ordinarios.sitio u (D.famP (D.par .marca))).2 ∈ T.lineas (D.famP (D.par .marca)) at hL
    have hh : (Ordinarios.sitio u (D.famP (D.par .marca))).2 ∈ T.lineas G := by
      rw [← hf]; exact hL
    have h₁ : G = (Ordinarios.sitio u (D.famP (D.par .marca))).1 := hf.symm
    rw [if_pos rfl,if_pos (And.intro h₁ hh),if_pos rfl]

theorem titularEje (hv : D.Valido) (hm : D.marca ≠ none) (ht : titular D ≠ 0) :
    Extremos.eje (D.famP (D.par .marca)) := by
  cases he : D.tipo .marca with
  | identidad =>
    have hf := (v_ident hv (ReinasRetorno.Marca.marcada hm) he).1
    obtain ⟨G,hg⟩ := Option.ne_none_iff_exists'.mp hm
    rw [hf,Diagrama.famP,hg]
    exact hv.2.2.2.2.1 G hg
  | campo =>
    by_contra hn
    apply ht
    rw [titular,peso,if_neg (by simp [he]),Ordinarios.simetria,
      ReinasEtiquetas.Ejes.sinArco hn,neg_zero]

theorem ejeAjeno {a : Puerto} (hd : D ∈ lista T) (ht : titular D ≠ 0)
    (ha : a ∈ D.primeros.erase (primero D)) (hc : D.tipo a = .campo) :
    a.esNudo = false ∧ (D.par a).esNudo = false ∧ D.famP a ≠ D.famP (D.par a) ∧
      ¬(Extremos.eje (D.famP a) ∧ Extremos.eje (D.famP (D.par a))) := by
  obtain ⟨hv,hm,ha',hq,hl⟩ := partida hd
  have he := titularEje hv hm ht
  have hp := (mem_filter.mp (mem_of_mem_erase ha)).1
  obtain ⟨hb,hi,hn,_⟩ := v_par hv hp
  have hj := ReinasRetorno.Marca.ajeno hv ha
  have hx := ReinasTerna.Puerto.cantidad hv hm ha'.2.1
  have hy := card_pos.mpr (show ((enlaces D).erase (primero D)).Nonempty from
    ⟨_,mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_filter.mpr ⟨hp,hc,
      (mem_filter.mp (mem_of_mem_erase ha)).2⟩⟩⟩)
  have h1 : D.q = 1 := by omega
  have h0 : D.m = 0 := by unfold Nudos.lista at hl;omega
  have sitio (v : Puerto) (hv : v ∈ D.Puertos) (hh : v ≠ .marca) :
      v = .sitio 0 (D.famP v) := by
    cases v with
    | marca => contradiction
    | nudo k t => have := ((nudo_mem ..).mp hv).1;omega
    | sitio i F => have h := ((sitio_mem ..).mp hv).1;rw [show i = 0 by omega];rfl
  obtain ⟨hm',_,hne,_⟩ := v_par hv (ReinasRetorno.Marca.marcada hm)
  have hx := sitio a hp hj.1
  have hy := sitio _ hb hj.2
  have hz := sitio _ hm' hne
  have eq : D.famP a ≠ D.famP (D.par a) := fun h =>
    hn (hy.trans ((congrArg (Puerto.sitio 0) h.symm).trans hx.symm))
  have hF : D.famP a ≠ D.famP (D.par .marca) := by
    intro h
    have hh := hx.trans ((congrArg (Puerto.sitio 0) h).trans hz.symm)
    exact hj.2 ((congrArg D.par hh).trans (v_par hv (ReinasRetorno.Marca.marcada hm)).2.1)
  have hG : D.famP (D.par a) ≠ D.famP (D.par .marca) := by
    intro h
    have hh := hy.trans ((congrArg (Puerto.sitio 0) h).trans hz.symm)
    exact hj.1 (hi.symm.trans ((congrArg D.par hh).trans (v_par hv
      (ReinasRetorno.Marca.marcada hm)).2.1))
  refine ⟨by rw [hx];rfl,by rw [hy];rfl,eq,?_⟩
  rintro ⟨h₁,h₂⟩
  rcases he with he|he <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    first | exact eq (h₁.trans h₂.symm) | exact hF (h₁.trans he.symm) | exact hG (h₂.trans he.symm)

theorem porPar {a : Puerto} (hd : D ∈ lista T) (ht : titular D ≠ 0)
    (ha : a ∈ D.primeros.erase (primero D))
    (hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L) :
    let X := (Balance.motor Y).T
    entrada X D (fun _ => u) (indices (T:=X) D u) 0 a (ReinasRetorno.Marca.nucleo Y (primero D) a) =
      (if D.tipo a = .campo then ReinasRetorno.Marca.sitio Y u else 1) * Ordinarios.signo D a := by
  intro X
  have hv := (partida hd).1
  have hp := (mem_filter.mp (mem_of_mem_erase ha)).1
  obtain ⟨hb,_,_,_⟩ := v_par hv hp
  obtain ⟨h₁,h₂⟩ := ReinasRetorno.Marca.ajeno hv ha
  have hx : D.lineaP X (fun _ => u) (indices (T:=X) D u) 0 a =
      Ordinarios.sitio u (D.famP a) := fijado s L u hp h₁
  have hy : D.lineaP X (fun _ => u) (indices (T:=X) D u) 0 (D.par a) =
      Ordinarios.sitio u (D.famP (D.par a)) := fijado s L u hb h₂
  cases hc : D.tipo a with
  | identidad =>
    have hf := (v_ident hv hp hc).1
    cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
      simp [entrada,orienta,Diagrama.entrada,Ordinarios.signo,delta,hc,ha,hb,hx,hy,hf]
  | campo =>
    obtain ⟨ha',hb',hne,he⟩ := ejeAjeno hd ht ha hc
    have hg : ReinasRetorno.Marca.nucleo Y (primero D) a = UnSitio.H Y := by
      funext x y; rw [ReinasRetorno.Marca.nucleo,if_neg (mem_erase.mp ha).1];rfl
    simp only [entrada,orienta,Ordinarios.signo,hc,ha',hb',hx,hy,hg,
      oblicua Y hu hne he,if_true,mul_one]

theorem casilla (hd : D ∈ lista T) (u : Fin n × Fin n) :
    (s:ℂ) * ReinasRetorno.Marca.comun Y D u = cargo D * ReinasRetorno.Marca.sitio Y u ^ 2 := by
  let X := (Balance.motor Y).T
  let l := indices (T:=X) D u
  obtain ⟨hv,hm,ha,hq,_⟩ := partida hd
  dsimp only [ReinasRetorno.Marca.comun]
  by_cases hu : cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L
  · have hl : l ∈ lineas X D := by
      refine Fintype.mem_piFinset.mpr fun k => ?_
      exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (Ordinarios.sitio u (D.fam k))).mpr
        (Ordinarios.vive Y hu _)
    rw [if_pos hl,← mul_assoc,precioFactor Y hm,cabeza Y hv hm hu,cargo]
    by_cases ht : titular D = 0
    · unfold titular at ht ⊢
      rw [ht]
      ring
    have hh : (D.primeros.erase (primero D)).filter (fun a => D.tipo a = .campo) =
        (enlaces D).erase (primero D) := by
      ext v
      simp only [Diagrama.primeros,enlaces,mem_filter,mem_erase]
      tauto
    have hd' (a) (ha' : a ∈ D.primeros.erase (primero D)) :
        entrada X D (fun _ => u) l 0 a (ReinasRetorno.Marca.nucleo Y (primero D) a) =
        (if D.tipo a = .campo then ReinasRetorno.Marca.sitio Y u else 1) * Ordinarios.signo D a :=
      porPar Y hd ht ha' hu
    rw [ReinasRetorno.Marca.resto,prod_congr rfl hd',
      prod_mul_distrib,← prod_filter,hh,prod_const,← ReinasTerna.Puerto.cantidad hv hm ha.2.1,
      pow_add,titular]
    ring
  have hs : ReinasRetorno.Marca.sitio Y u = 0 := if_neg hu
  simp [hs,zero_pow hq.ne']

theorem diagonal :
    (s:ℂ) * ordinarios Y = (importe 1 + importe 2) * Ordinarios.diagonal Y := by
  rw [← completa,ordinarios]
  change (s:ℂ) * (∑ D ∈ lista (Balance.motor Y).T, ∑ u, ReinasRetorno.Marca.comun Y D u) = _
  rw [universal,mul_sum,sum_mul]
  refine sum_congr rfl fun D h => ?_
  rw [Ordinarios.diagonal,mul_sum,mul_sum]
  exact sum_congr rfl fun u _ => casilla Y h u

theorem concluye (h : importe 1 + importe 2 = 0) : ReinasTransferencias.Fila.marcada Y := by
  rw [simplifica,mul_assoc,diagonal,h,zero_mul,mul_zero]

end
end ReinasContraccion.Marcada
