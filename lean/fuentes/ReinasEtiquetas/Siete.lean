import ReinasFisica

/-! Los dos sitios ordinarios del vacío. Se particiona el catálogo propio
de la constante. La clase de un diagrama se deduce contando sus puertos. -/
namespace ReinasEtiquetas.Siete
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina ReinasRamas
open ReinasFisica.Ordinarios
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {D : Diagrama} {k : ℕ}

def boca (D : Diagrama) (k : ℕ) : Finset Puerto :=
  (range (D.puertos k)).image (Puerto.nudo k)

def identidades (D : Diagrama) (k : ℕ) :=
  (boca D k).filter fun p => D.tipo p = .identidad

def puntas (D : Diagrama) (k : ℕ) := boca D k \ identidades D k

def extremos (D : Diagrama) := D.Puertos.filter fun p => D.tipo p = .campo

theorem enBoca {p : Puerto} : p ∈ boca D k ↔ ∃ t < D.puertos k, Puerto.nudo k t = p := by
  simp only [boca,mem_image,mem_range]

theorem total (D : Diagrama) (k : ℕ) :
    (puntas D k).card + (identidades D k).card = D.puertos k := by
  have hs : identidades D k ⊆ boca D k := filter_subset _ _
  rw [puntas,card_sdiff_add_card_eq_card hs,boca,
    card_image_of_injective _ (show Function.Injective (Puerto.nudo k) from
      fun _ _ e => (Puerto.nudo.inj e).2),card_range]

theorem enExtremos (hk : k < D.m) : puntas D k ⊆ extremos D := by
  intro p hp
  obtain ⟨hb,hi⟩ := mem_sdiff.mp hp
  obtain ⟨t,ht,rfl⟩ := enBoca.mp hb
  refine mem_filter.mpr ⟨(nudo_mem _ _ _).mpr ⟨hk,ht⟩,?_⟩
  cases h : D.tipo (.nudo k t) with
  | campo => rfl
  | identidad => exact (hi (mem_filter.mpr ⟨hb,h⟩)).elim

theorem separadas {l : ℕ} (D : Diagrama) (h : k ≠ l) : Disjoint (puntas D k) (puntas D l) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨t,_,rfl⟩ := enBoca.mp (mem_sdiff.mp hp).1
  obtain ⟨u,_,he⟩ := enBoca.mp (mem_sdiff.mp hq).1
  exact h (Puerto.nudo.inj he).1.symm

/-- Cada identidad del nudo es el par de un puerto de sitio de su
propia familia. La imagen tiene como máximo un elemento por sitio. -/
theorem cobertura (hf : Forma D) (hk : k < D.m) :
    identidades D k ⊆ (range D.q).image (fun i => D.par (.sitio i (D.fam k))) := by
    intro p hp
    obtain ⟨hb,hi⟩ := mem_filter.mp hp
    obtain ⟨t,ht,rfl⟩ := enBoca.mp hb
    have hm := (nudo_mem D k t).mpr ⟨hk,ht⟩
    obtain ⟨ha,hb,_,_⟩ := v_par hf.valida hm
    obtain ⟨he,hn⟩ := v_ident hf.valida hm hi
    cases h : D.par (.nudo k t) with
    | marca => simp [h,marca_mem,hf.marca] at ha
    | nudo => simp [h,Puerto.esNudo] at hn
    | sitio i G =>
      rw [h] at he ha hb
      have hg : G = D.fam k := he
      rw [hg] at hb
      exact mem_image.mpr ⟨i,mem_range.mpr ((sitio_mem _ _ _).mp ha).1,hb⟩

theorem dos (hf : Forma D) (hk : k < D.m) : (identidades D k).card ≤ 2 := by
  exact (card_le_card (cobertura hf hk)).trans (card_image_le.trans (by rw [card_range,hf.sitios]))

theorem sinIdentidades (hf : Forma D) (hk : k < D.m) :
    libre D k ↔ (identidades D k).card = 0 := by
  rw [card_eq_zero]
  constructor
  · intro h
    apply eq_empty_of_forall_not_mem
    intro p hp
    obtain ⟨hb,hi⟩ := mem_filter.mp hp
    obtain ⟨t,ht,rfl⟩ := enBoca.mp hb
    have hx := esCampo hf.valida hf.marca h ((nudo_mem D k t).mpr ⟨hk,ht⟩)
    rw [hi] at hx
    contradiction
  · intro he h
    obtain ⟨i,F,t,hi,hF,ht,hp⟩ := h
    obtain ⟨ha,_,_,hb⟩ := v_par hf.valida ((sitio_mem D i F).mpr ⟨hi,hF⟩)
    rw [hp] at ha hb
    have hm : Puerto.nudo k t ∈ identidades D k := mem_filter.mpr
      ⟨enBoca.mpr ⟨t,((nudo_mem _ _ _).mp ha).2,rfl⟩,hb.trans ht⟩
    rw [he] at hm
    exact not_mem_empty _ hm

/-- La conexión fuerza que un nudo libre deje al menos un extremo
fuera de sí mismo, incluso si todos sus demás pares son bucles. -/
theorem salida (hf : Forma D) (hk : k < D.m) (hl : libre D k) :
    (puntas D k).card < (extremos D).card := by
  by_contra! h
  have he := eq_of_subset_of_card_le (enExtremos hk) h
  let Z : Set Vertice := {Vertice.nudo k}
  have cerrado (p) (hp : p ∈ D.Puertos) (hz : p.vertice ∈ Z) : (D.par p).vertice ∈ Z := by
    have hc : D.tipo p = .campo := by
      cases p with
      | nudo l t =>
        have h : l = k := Vertice.nudo.inj hz
        subst l
        exact esCampo hf.valida hf.marca hl hp
      | sitio => simp [Z,Puerto.vertice] at hz
      | marca => simp [Z,Puerto.vertice] at hz
    obtain ⟨hq,_,_,ht⟩ := v_par hf.valida hp
    have hx : D.par p ∈ extremos D := mem_filter.mpr ⟨hq,ht.trans hc⟩
    rw [← he] at hx
    obtain ⟨t,_,ht⟩ := enBoca.mp (mem_sdiff.mp hx).1
    rw [← ht]
    exact Set.mem_singleton _
  have h₁ : Puerto.nudo k 0 ∈ D.Puertos :=
    (nudo_mem _ _ _).mpr ⟨hk,lt_of_lt_of_le (by decide : 0 < 3) (v_puertos hf.valida hk)⟩
  have hq : 0 < D.q := by rw [hf.sitios]; decide
  have hc := v_card hf.valida (i:=0) hq
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (D.dirs 0).card by omega)
  have hh := hf.conexo.2 Z cerrado ⟨_,h₁,Set.mem_singleton _⟩ _ ((sitio_mem D 0 G).mpr ⟨hq,hG⟩)
  simp [Z,Puerto.vertice] at hh

theorem libres (D : Diagrama) : ((range D.m).filter (libre D)).card = D.f := by
  unfold Diagrama.f
  exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)

theorem cuentaUno (hf : Forma D) (hm : D.m = 1) :
    D.f = if (identidades D 0).card = 0 then 1 else 0 := by
  have he := sinIdentidades hf (show 0 < D.m by omega)
  rw [← libres,hm,range_one]
  by_cases h : libre D 0
  · simp [filter_singleton,h,he.mp h]
  simp [filter_singleton,h,mt he.mpr h]

theorem cuentaDos (hf : Forma D) (hm : D.m = 2) :
    D.f = (if (identidades D 0).card = 0 then 1 else 0) +
      (if (identidades D 1).card = 0 then 1 else 0) := by
  have he := sinIdentidades hf (show 0 < D.m by omega)
  have he' := sinIdentidades hf (show 1 < D.m by omega)
  rw [← libres,hm,show range 2 = {0,1} by decide]
  by_cases h : libre D 0 <;> by_cases h' : libre D 1 <;>
    simp [← he,← he',filter_insert,filter_singleton,h,h']

inductive Caso
  | sin | simple | doble | cuatro | fijos | libre | mixto
  deriving DecidableEq

/-- Describe un nudo por su aridad y número de identidades. -/
def nudo (D : Diagrama) (k a i : ℕ) : Prop :=
  D.puertos k = a ∧ (identidades D k).card = i

/-- Los dos nudos del caso mixto siguen numerados. Ambas ordenaciones
se mantienen en la misma clase. -/
def perfil (D : Diagrama) : Caso → Prop
  | .sin => D.m = 0 ∧ D.f = 0 ∧ D.k = 1
  | .simple => D.m = 1 ∧ D.f = 0 ∧ D.k = 1 ∧ nudo D 0 3 1
  | .doble => D.m = 1 ∧ D.f = 0 ∧ D.k = 1 ∧ nudo D 0 3 2
  | .cuatro => D.m = 1 ∧ D.f = 0 ∧ D.k = 1 ∧ nudo D 0 4 2
  | .fijos => D.m = 2 ∧ D.f = 0 ∧ D.k = 1 ∧ nudo D 0 3 2 ∧ nudo D 1 3 2
  | .libre => D.m = 1 ∧ D.f = 1 ∧ D.k = 2 ∧ nudo D 0 3 0
  | .mixto => D.m = 2 ∧ D.f = 1 ∧ D.k = 2 ∧
      ((nudo D 0 3 0 ∧ nudo D 1 3 2) ∨ (nudo D 0 3 2 ∧ nudo D 1 3 0))

def clase (D : Diagrama) : Caso :=
  if D.m = 0 then .sin
  else if D.m = 1 then
    if D.f = 1 then .libre
    else if D.puertos 0 = 4 then .cuatro
    else if (identidades D 0).card = 1 then .simple else .doble
  else if D.f = 1 then .mixto else .fijos

theorem identifica {c : Caso} (h : perfil D c) : clase D = c := by
  cases c <;> simp only [perfil,nudo] at h <;>
    simp [clase,h.1,h.2.1] <;> (try split_ifs) <;> first | rfl | omega

theorem aLoSumoUno {c d : Caso} (h : perfil D c) (g : perfil D d) : c = d :=
  (identifica h).symm.trans (identifica g)

theorem uno (hf : Forma D) (hr : D.rango = 2) (hm : D.m = 1) :
    perfil D (clase D) := by
  have h₀ : 0 < D.m := by omega
  have h₁ := total D 0
  have h₂ := v_puertos hf.valida h₀
  have h₃ := dos hf h₀
  have h₄ := cuentaUno hf hm
  have h₅ := card_le_card (enExtremos h₀)
  have h₆ : (extremos D).card ≤ 2*D.k := fn_campo hf.valida
  have h₇ := campos hf hr
  by_cases h : (identidades D 0).card = 0
  · have h₈ := salida hf h₀ ((sinIdentidades hf h₀).mpr h)
    have h₉ : D.f = 1 := h₄.trans (if_pos h)
    have hh : perfil D .libre := by simp only [perfil,nudo]; omega
    rw [identifica hh]
    exact hh
  have h₈ : D.f = 0 := h₄.trans (if_neg h)
  by_cases ha : D.puertos 0 = 4
  · have hh : perfil D .cuatro := by simp only [perfil,nudo]; omega
    rw [identifica hh]
    exact hh
  by_cases hb : (identidades D 0).card = 1
  · have hh : perfil D .simple := by simp only [perfil,nudo]; omega
    rw [identifica hh]
    exact hh
  have hh : perfil D .doble := by simp only [perfil,nudo]; omega
  rw [identifica hh]
  exact hh

theorem dosNudos (hf : Forma D) (hr : D.rango = 2) (hm : D.m = 2) :
    perfil D (clase D) := by
  have h₀ : 0 < D.m := by omega
  have h₁ : 1 < D.m := by omega
  have h₂ := total D 0
  have h₃ := total D 1
  have h₄ := v_puertos hf.valida h₀
  have h₅ := v_puertos hf.valida h₁
  have h₆ := dos hf h₀
  have h₇ := dos hf h₁
  have h₈ := cuentaDos hf hm
  have h₉ := card_le_card (union_subset (enExtremos h₀) (enExtremos h₁))
  rw [card_union_of_disjoint (separadas D (by decide : 0 ≠ 1))] at h₉
  have hK : (extremos D).card ≤ 2*D.k := fn_campo hf.valida
  have hk := campos hf hr
  have hu := unLibre hf hr
  by_cases h : D.f = 0
  · have hh : perfil D .fijos := by simp only [perfil,nudo]; omega
    rw [identifica hh]
    exact hh
  have hh : perfil D .mixto := by
    simp only [perfil,nudo]
    split_ifs at h₈ <;> omega
  rw [identifica hh]
  exact hh

theorem clasifica (h : D ∈ lista referencia) : perfil D (clase D) := by
  obtain ⟨hf,hr⟩ := catalogada h
  have hm := limite hf hr
  rcases (show D.m = 0 ∨ D.m = 1 ∨ D.m = 2 by omega) with h|h|h
  · have hx : D.f = 0 := by rw [← libres,h]; simp
    have hh : perfil D .sin := ⟨h,hx,by rw [campos hf hr,hx]⟩
    rw [identifica hh]
    exact hh
  · exact uno hf hr h
  · exact dosNudos hf hr h

theorem unica (h : D ∈ lista referencia) : ∃! c, perfil D c :=
  ⟨_,clasifica h,fun _ hc => (identifica hc).symm⟩

def grupo (c : Caso) := (lista referencia).filter fun D => clase D = c

theorem pertenece (c : Caso) :
    D ∈ grupo c ↔ D ∈ lista referencia ∧ perfil D c := by
  rw [grupo,mem_filter]
  exact ⟨fun ⟨h,hc⟩ => ⟨h,hc ▸ clasifica h⟩,fun ⟨h,hc⟩ => ⟨h,identifica hc⟩⟩

theorem disjuntos {c d : Caso} (h : c ≠ d) : Disjoint (grupo c) (grupo d) := by
  apply disjoint_left.mpr
  intro D hc hd
  exact h (aLoSumoUno ((pertenece c).mp hc).2 ((pertenece d).mp hd).2)

def peso (D : Diagrama) := Paralelas.factor referencia D * contraccion D

def importe (c : Caso) := ∑ D ∈ grupo c, peso D

def todos : Finset Caso := {.sin,.simple,.doble,.cuatro,.fijos,.libre,.mixto}

theorem exhaustivo (c : Caso) : c ∈ todos := by
  cases c <;> simp [todos]

theorem catalogo : constante = ∑ c ∈ todos, importe c := by
  simp only [importe,grupo,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_eq_single_of_mem (clase D) (exhaustivo _)]
  · rw [if_pos rfl]
    rfl
  exact fun c _ hc => if_neg (Ne.symm hc)

theorem particion : constante =
    importe .sin + importe .simple + importe .doble + importe .cuatro +
    importe .fijos + importe .libre + importe .mixto := by
  rw [catalogo]
  simp [todos,add_assoc]

theorem reduce : constante = ReinasFisica.Cierre.valorDos ↔
    importe .sin + importe .simple + importe .doble + importe .cuatro +
    importe .fijos + importe .libre + importe .mixto = ReinasFisica.Cierre.valorDos := by
  rw [particion]

/-- El factor con los dos factoriales y los pesos de los nudos. -/
def factor : Caso → ℂ
  | .sin => 1/2
  | .simple | .doble | .libre => 1/6
  | .cuatro => -(1/8)
  | .fijos | .mixto => 1/36

def exterior (m : ℕ) (v : ℕ → ℕ) : ℂ :=
  ((1 / (((2 : ℕ).factorial : ℝ)*m.factorial) : ℝ) : ℂ) *
    ((∏ κ : Fin m, pesoNudo (v κ) : ℝ) : ℂ)

theorem valorExterior {c : Caso} (h : perfil D c) : exterior D.m D.puertos = factor c := by
  cases c <;> simp only [perfil,nudo] at h
  · rw [h.1]
    norm_num [exterior,factor,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_one]
    norm_num [h.2.2.2.1,factor,pesoNudo,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_one]
    norm_num [h.2.2.2.1,factor,pesoNudo,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_one]
    norm_num [h.2.2.2.1,factor,pesoNudo,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_two]
    norm_num [h.2.2.2.1.1,h.2.2.2.2.1,factor,pesoNudo,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_one]
    norm_num [h.2.2.2.1,factor,pesoNudo,Nat.factorial]
  · rw [h.1,exterior,Fin.prod_univ_two]
    rcases h.2.2.2 with a|a <;>
      norm_num [a.1.1,a.2.1,factor,pesoNudo,Nat.factorial]

theorem factorReal {c : Caso} (h : D ∈ grupo c) : Paralelas.factor referencia D = factor c := by
  obtain ⟨hd,hp⟩ := (pertenece c).mp h
  have hf := (catalogada hd).1
  rw [← valorExterior hp]
  simp [Paralelas.factor,Diagrama.pesoMarca,hf.marca,hf.sitios,exterior]

theorem interior (c : Caso) : importe c = factor c * ∑ D ∈ grupo c, contraccion D := by
  rw [importe,mul_sum]
  exact sum_congr rfl fun _ h => congrArg (· * contraccion _) (factorReal h)

/-- Posiciones ordenadas de las identidades hacia el sitio cero y
el sitio uno. No se divide por el intercambio de los dos sitios. -/
def pares (l : ℕ) := (range l ×ˢ range l).filter fun p => p.1 ≠ p.2

theorem seis : (pares 3).card = 6 := by decide
theorem doce : (pares 4).card = 12 := by decide

def asigna (D : Diagrama) (k : ℕ) (p : ℕ × ℕ) : Prop :=
  D.par (.sitio 0 (D.fam k)) = .nudo k p.1 ∧
  D.par (.sitio 1 (D.fam k)) = .nudo k p.2

theorem asignacion (hf : Forma D) (hk : k < D.m) (hi : (identidades D k).card = 2) :
    ∃! p, p ∈ pares (D.puertos k) ∧ asigna D k p := by
  let g (i : ℕ) := D.par (.sitio i (D.fam k))
  have he : identidades D k = (range D.q).image g := by
    refine eq_of_subset_of_card_le (cobertura hf hk) ?_
    exact card_image_le.trans (by rw [card_range,hf.sitios,hi])
  have h (i : ℕ) (hi : i < 2) : ∃ t < D.puertos k, Puerto.nudo k t = g i := by
    have hm : g i ∈ identidades D k := by
      rw [he]
      exact mem_image_of_mem g (mem_range.mpr (by rw [hf.sitios]; exact hi))
    exact enBoca.mp (mem_filter.mp hm).1
  obtain ⟨a,ha,h₀⟩ := h 0 (by decide)
  obtain ⟨b,hb,h₁⟩ := h 1 (by decide)
  have hn : a ≠ b := by
    intro hab
    have hg : g 0 = g 1 := h₀.symm.trans ((congrArg (Puerto.nudo k) hab).trans h₁)
    rw [he,hf.sitios,show range 2 = {0,1} by decide] at hi
    simp [hg] at hi
  refine ⟨(a,b),⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩,hn⟩,
    h₀.symm,h₁.symm⟩,?_⟩
  intro p hp
  exact Prod.ext (Puerto.nudo.inj (hp.2.1.symm.trans h₀.symm)).2
    (Puerto.nudo.inj (hp.2.2.symm.trans h₁.symm)).2

/-- Descomposición efectiva de la suma en las seis o doce asignaciones.
Queda por identificar los diagramas dentro de cada parte. -/
theorem porPuertos {c : Caso} {l : ℕ}
    (h : ∀ D ∈ grupo c, k < D.m ∧ nudo D k l 2) :
    importe c = factor c * ∑ p ∈ pares l, ∑ D ∈ grupo c with asigna D k p, contraccion D := by
  rw [interior]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hk,hl,hi⟩ := h D hd
  obtain ⟨p,⟨hp,ha⟩,hu⟩ := asignacion (catalogada ((pertenece c).mp hd).1).1 hk hi
  rw [hl] at hp hu
  rw [sum_eq_single_of_mem p hp,if_pos ha]
  exact fun q hq hn => if_neg (fun g => hn (hu q ⟨hq,g⟩))

theorem doble :
    importe .doble = 1/6 * ∑ p ∈ pares 3,
      ∑ D ∈ grupo .doble with asigna D 0 p, contraccion D := by
  apply porPuertos (c := .doble) (k := 0) (l := 3)
  intro D hd
  have h := ((pertenece .doble).mp hd).2
  rw [perfil] at h
  exact ⟨by rw [h.1]; decide,h.2.2.2⟩

theorem cuatro :
    importe .cuatro = -(1/8) * ∑ p ∈ pares 4,
      ∑ D ∈ grupo .cuatro with asigna D 0 p, contraccion D := by
  apply porPuertos (c := .cuatro) (k := 0) (l := 4)
  intro D hd
  have h := ((pertenece .cuatro).mp hd).2
  rw [perfil] at h
  exact ⟨by rw [h.1]; decide,h.2.2.2⟩

end
end ReinasEtiquetas.Siete

