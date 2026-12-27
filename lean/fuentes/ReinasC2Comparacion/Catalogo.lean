import ReinasC2Soportes

/-! La marca del catálogo axial, sin sitios. Se cuentan las valencias y se
suman sus tres decoraciones sobre la misma involución de puertos. -/
namespace ReinasC2Comparacion.Catalogo
open Finset ReinasCoste ReinasCoste.Diagrama ReinasConjunto
open ReinasPuente.Fondo ReinasC2Campo.Marca
open ReinasC2Radios.Wick (cruce)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {D E : Diagrama} {g : ℕ} {p : Puerto}

theorem datos : D ∈ nudos g ↔ D.Valido ∧ D.Conexo ∧ D.marca.isSome = true ∧
    D.coste = (g:ℤ) ∧ D.q = 0 ∧ ∀ i : Fin D.m, Ax (D.fam i) := by
  rw [nudos,mem_filter,(sumasFinitas g (torresLazos 1)).2.choose_spec.1]
  cases D.marca <;> simp [and_assoc]

/-- El puerto del par marcado que se contabiliza en el producto. -/
def punta (D : Diagrama) :=
  if Puerto.marca.orden < (D.par .marca).orden then Puerto.marca else D.par .marca

theorem enPunta (hv : D.Valido) (hm : D.marca.isSome) :
    punta D ∈ D.primeros := by
  have hp := (marca_mem D).mpr hm
  obtain ⟨hh,he,hn,_⟩ := v_par hv hp
  unfold punta
  split
  · exact mem_filter.mpr ⟨hp,by assumption⟩
  next h =>
    refine mem_filter.mpr ⟨hh,?_⟩
    rw [he]
    exact lt_of_le_of_ne (le_of_not_gt h) (fun e => hn (orden_inj e))

theorem unica (hv : D.Valido) (hp : p ∈ D.primeros)
    (h : p = .marca ∨ D.par p = .marca) : p = punta D := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  rcases h with rfl|h
  · unfold punta; rw [if_pos hb]
  have he := (v_par hv ha).2.1
  rw [h] at he hb
  simp [punta,he,not_lt.mpr hb.le]

theorem pares (hv : D.Valido) :
    D.Puertos.card = 2 * D.primeros.card := by
  have hu : D.Puertos = D.primeros ∪ D.primeros.image D.par := by
    refine Subset.antisymm ?_ (union_subset (filter_subset _ _) ?_)
    · intro p hp
      obtain ⟨hh,he,hn,_⟩ := v_par hv hp
      by_cases h : p.orden < (D.par p).orden
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
      refine mem_union_right _ (mem_image.mpr ⟨D.par p,mem_filter.mpr ⟨hh,?_⟩,he⟩)
      rw [he]
      exact lt_of_le_of_ne (le_of_not_gt h) (fun e => hn (orden_inj e))
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (v_par hv (mem_filter.mp hq).1).1
  have hd : Disjoint D.primeros (D.primeros.image D.par) := by
    refine disjoint_left.mpr fun p hp ht => ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have hx := (mem_filter.mp hp).2
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    rw [(v_par hv hq).2.1] at hx
    exact (not_lt.mpr hl.le) hx
  have hi : Set.InjOn D.par (↑D.primeros : Set Puerto) := by
    intro p hp q hq he
    exact (v_par hv (mem_filter.mp hp).1).2.1.symm.trans
      ((congrArg D.par he).trans (v_par hv (mem_filter.mp hq).1).2.1)
  rw [hu,card_union_of_disjoint hd,card_image_iff.mpr hi,two_mul]

/-- La única identidad posible paga una unidad a xb. -/
theorem costePares (hv : D.Valido) (hq : D.q = 0) (hm : D.marca.isSome) :
    D.coste = (D.primeros.card : ℤ) - D.m := by
  have ht (p : Puerto) (hp : p ∈ D.primeros) :
      D.tipo p ≠ .campo ↔ p = punta D ∧ D.tipo .marca = .identidad := by
    constructor
    · intro he
      have hi : D.tipo p = .identidad := by cases h : D.tipo p <;> simp [h] at he ⊢
      have h := hayMarca hv hq (mem_filter.mp hp).1 hi
      refine ⟨unica hv hp h,?_⟩
      rcases h with rfl|h
      · exact hi
      rw [← h,(v_par hv (mem_filter.mp hp).1).2.2.2,hi]
    · rintro ⟨rfl,he⟩
      unfold punta
      split
      · simp [he]
      · simp [(v_par hv ((marca_mem D).mpr hm)).2.2.2,he]
  have hc := filter_card_add_filter_neg_card_eq_card (s:=D.primeros) (fun p => D.tipo p = .campo)
  rw [fa_card_campo,filter_congr ht] at hc
  have hb : D.primeros.card = D.k + D.xb := by
    by_cases h : D.tipo .marca = .identidad <;>
      simp [h,xb,hm,enPunta hv hm,filter_eq'] at hc ⊢ <;> omega
  have hr := rd_rango_le D
  have hf : D.f = D.m := by simp [f,hq]
  unfold coste
  omega

theorem puertos (hq : D.q = 0) (hm : D.marca.isSome) :
    D.Puertos.card = (∑ k ∈ range D.m, D.puertos k) + 1 := by
  let S := (range D.m).sigma fun k => range (D.puertos k)
  let u : (Σ _ : ℕ, ℕ) → Puerto := fun x => .nudo x.1 x.2
  have hi : Function.Injective u := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    obtain ⟨rfl,rfl⟩ := Puerto.nudo.inj he
    rfl
  have he : D.Puertos = insert Puerto.marca (S.image u) := by
    ext p
    cases p <;> simp [sitio_mem,nudo_mem,marca_mem,hq,hm,S,u]
  have hn : Puerto.marca ∉ S.image u := by simp [u]
  rw [he,card_insert_of_not_mem hn,card_image_of_injective _ hi]
  simp [S,card_sigma]

/-- El grado de la lista ordenada más la unidad de la marca es el doble del coste. -/
theorem grado (hd : D ∈ nudos g) :
    1 + (∑ k ∈ range D.m, (D.puertos k - 2)) = 2*g ∧
    D.m + 1 ≤ 2*g ∧ (∑ k ∈ range D.m, D.puertos k) + 1 = 2*(g+D.m) := by
  obtain ⟨hv,_,hm,hg,hq,_⟩ := datos.mp hd
  have he := costePares hv hq hm
  have hh := pares hv
  rw [puertos hq hm] at hh
  have hb : 3*D.m ≤ ∑ k ∈ range D.m, D.puertos k := by
    simpa [mul_comm] using sum_le_sum (s:=range D.m) (f:=fun _ => (3:ℕ))
      (fun k hk => v_puertos hv (mem_range.mp hk))
  have hs : (∑ k ∈ range D.m, (D.puertos k - 2)) + D.m*2 =
      ∑ k ∈ range D.m, D.puertos k := by
    rw [show D.m*2 = ∑ _ ∈ range D.m, (2:ℕ) by simp,← sum_add_distrib]
    exact sum_congr rfl fun k hk => Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 3)
      (v_puertos hv (mem_range.mp hk)))
  omega

theorem perfiles (hd : D ∈ nudos 2) :
    (D.m = 1 ∧ D.puertos 0 = 5) ∨
    (D.m = 2 ∧ D.puertos 0 = 3 ∧ D.puertos 1 = 4) ∨
    (D.m = 2 ∧ D.puertos 0 = 4 ∧ D.puertos 1 = 3) ∨
    (D.m = 3 ∧ D.puertos 0 = 3 ∧ D.puertos 1 = 3 ∧ D.puertos 2 = 3) := by
  obtain ⟨_,hb,hs⟩ := grado hd
  have ht := (datos.mp hd).1
  rcases show D.m = 0 ∨ D.m = 1 ∨ D.m = 2 ∨ D.m = 3 by omega with h|h|h|h
  · simp [h] at hs
  · norm_num [h,sum_range_succ] at hs
    omega
  · have := v_puertos ht (κ:=0) (by omega)
    have := v_puertos ht (κ:=1) (by omega)
    norm_num [h,sum_range_succ] at hs
    omega
  · have := v_puertos ht (κ:=0) (by omega)
    have := v_puertos ht (κ:=1) (by omega)
    have := v_puertos ht (κ:=2) (by omega)
    norm_num [h,sum_range_succ] at hs
    omega

/-- Sólo cambian el color de la marca y el tipo de su par. -/
def pinta (D : Diagrama) (F : Fam) (t : Tipo) : Diagrama :=
  { D with marca := some F,
           tipo := fun p => if p = .marca ∨ D.par p = .marca then t else D.tipo p }

def eje (D : Diagrama) : Fam :=
  match D.par .marca with
  | .nudo k _ => D.fam k
  | _ => .R

theorem vecino (hd : D ∈ nudos g) :
    Ax (eje D) ∧ D.famP (D.par .marca) = eje D ∧ (D.par .marca).esNudo = true := by
  obtain ⟨hv,_,hm,_,hq,hf⟩ := datos.mp hd
  obtain ⟨hp,_,hn,_⟩ := v_par hv ((marca_mem D).mpr hm)
  unfold eje
  cases he : D.par .marca with
  | marca => contradiction
  | sitio i F =>
    rw [he,sitio_mem] at hp
    omega
  | nudo i j =>
    rw [he,nudo_mem] at hp
    exact ⟨hf ⟨i,hp.1⟩,rfl,rfl⟩

theorem soporte (hm : D.marca.isSome) (F : Fam) (t : Tipo) :
    (pinta D F t).Puertos = D.Puertos := by
  simp [Puertos,puertosMarca,pinta,hm,puertosNudo,puertosSitio]

theorem otraFamilia (F : Fam) (t : Tipo) (h : p ≠ .marca) :
    (pinta D F t).famP p = D.famP p := by
  cases p <;> first | rfl | contradiction

theorem admisible (hd : D ∈ nudos g) {F : Fam} {t : Tipo}
    (hF : Ax F) (hi : t = .identidad → F = eje D) : pinta D F t ∈ nudos g := by
  obtain ⟨hv,hc,hm,hg,hq,hf⟩ := datos.mp hd
  have ha := (marca_mem D).mpr hm
  have hP := soporte hm F t
  have he : (pinta D F t).Valido := by
    refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_,?_,?_,?_⟩
    · intro G h
      have h' : F = G := Option.some.inj h
      exact h' ▸ hF
    · intro p hp
      rw [hP] at hp
      obtain ⟨hu,ha',hn,ht⟩ := v_par hv hp
      refine ⟨hP.symm ▸ hu,ha',hn,?_⟩
      simp only [pinta,ha',ht,or_comm]
    · intro p hp
      rw [hP] at hp
      obtain ⟨hh,h⟩ := v_fuera hv hp
      have hn : p ≠ .marca := fun e => hp (e.symm ▸ ha)
      exact ⟨hh,by simp [pinta,hh,h,hn]⟩
    intro p hp ht
    rw [hP] at hp
    change (if p = .marca ∨ D.par p = .marca then t else D.tipo p) = .identidad at ht
    have hr : p = .marca ∨ D.par p = .marca := by
      by_contra hn
      exact hn (hayMarca hv hq hp ((if_neg hn).symm.trans ht))
    rw [if_pos hr] at ht
    have hz : (pinta D F t).famP (D.par .marca) = F :=
      (otraFamilia F t (v_par hv ha).2.2.1).trans ((vecino hd).2.1.trans (hi ht).symm)
    rcases hr with rfl|h
    · exact ⟨hz,by simp [Puerto.esNudo]⟩
    have hu := (v_par hv hp).2.1
    rw [h] at hu
    rw [hu] at hz
    change (pinta D F t).famP (D.par p) = _ ∧ ¬ (_ ∧ (D.par p).esNudo = true)
    rw [h]
    exact ⟨hz.symm,by simp [Puerto.esNudo]⟩
  refine datos.mpr ⟨he,(conexo_congr hP rfl).mpr hc,rfl,?_,hq,hf⟩
  rw [costePares he hq rfl,← hg,costePares hv hq hm]
  unfold primeros
  rw [hP]
  rfl

theorem absorbe (D : Diagrama) (F G : Fam) (t u : Tipo) :
    pinta (pinta D F t) G u = pinta D G u := by
  apply Diagrama.ext <;> try rfl
  funext p
  by_cases h : p = .marca ∨ D.par p = .marca <;> simp [pinta,h]

theorem restaura (hd : D ∈ nudos g) :
    pinta D (D.famP .marca) (D.tipo .marca) = D := by
  obtain ⟨hv,_,hm,_⟩ := datos.mp hd
  apply Diagrama.ext <;> try rfl
  · change some (D.marca.getD .R) = D.marca
    cases h : D.marca <;> simp [h] at hm ⊢
  funext p
  change (if p = .marca ∨ D.par p = .marca then D.tipo .marca else D.tipo p) = _
  split
  next h =>
    rcases h with rfl|h
    · rfl
    by_cases hp : p ∈ D.Puertos
    · rw [← h]; exact (v_par hv hp).2.2.2
    · have he := (v_fuera hv hp).1
      rw [he] at h
      rw [h]
  · rfl

def base (D : Diagrama) := pinta D .R .campo
def modelos (g : ℕ) := (nudos g).image base
def variantes (D : Diagrama) : Finset Diagrama :=
  {pinta D (eje D) .identidad, pinta D .R .campo, pinta D .C .campo}

theorem modelo (he : E ∈ modelos g) : E ∈ nudos g ∧ base E = E := by
  obtain ⟨D,hd,rfl⟩ := mem_image.mp he
  exact ⟨admisible hd (Or.inl rfl) (by simp),absorbe D _ _ _ _⟩

theorem fibra (he : E ∈ modelos g) :
    ((nudos g).filter fun D => base D = E) = variantes E := by
  obtain ⟨hh,hb⟩ := modelo he
  ext D
  simp only [mem_filter,variantes,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hd,rfl⟩
    have hf := marcaAx (datos.mp hd).1 (datos.mp hd).2.2.1
    have hr := restaura hd
    unfold base
    rw [absorbe,absorbe,absorbe]
    change D = pinta D (eje D) .identidad ∨ _
    cases ht : D.tipo .marca with
    | identidad =>
      have hf' := (v_ident (datos.mp hd).1 ((marca_mem D).mpr (datos.mp hd).2.2.1) ht).1
      rw [← (vecino hd).2.1,hf',← ht]
      exact Or.inl hr.symm
    | campo =>
      rw [ht] at hr
      rcases hf with h|h <;> rw [h] at hr
      · exact Or.inr (Or.inl hr.symm)
      · exact Or.inr (Or.inr hr.symm)
  have h (F : Fam) (t : Tipo) : base (pinta E F t) = E :=
    (absorbe E F .R t .campo).trans hb
  rintro (rfl|rfl|rfl)
  · exact ⟨admisible hh (vecino hh).1 (fun _ => rfl),h _ _⟩
  · exact ⟨admisible hh (Or.inl rfl) (by simp),h _ _⟩
  · exact ⟨admisible hh (Or.inr rfl) (by simp),h _ _⟩

/-- Los dos signos axiales en la lectura de Wick. -/
def signo (F : Fam) : ℝ := if F = .R then 1 else -1
def resto (D : Diagrama) : ℝ :=
  ∏ p ∈ D.primeros.erase (punta D), cruce (signo (D.famP p)) (signo (D.famP (D.par p)))

theorem nudo (hd : D ∈ nudos g) (hp : p ∈ D.Puertos) (hn : p ≠ .marca) :
    p.esNudo = true ∧ Ax (D.famP p) := by
  obtain ⟨_,_,_,_,hq,hf⟩ := datos.mp hd
  cases p with
  | marca => contradiction
  | sitio i F => rw [sitio_mem] at hp; omega
  | nudo i j => exact ⟨rfl,hf ⟨i,((nudo_mem D i j).mp hp).1⟩⟩

theorem covarianza {F G : Fam} (hF : Ax F) (hG : Ax G) :
    campoTorres 1 (F,0) (G,0) = cruce (signo F) (signo G) := by
  rcases hF with rfl|rfl <;> rcases hG with rfl|rfl <;>
    norm_num [signo,cruce,campoTorres,show Fam.C ≠ Fam.R by decide,
      show Fam.R ≠ Fam.C by decide]

theorem ordinario (hd : D ∈ nudos g) (hp : p ∈ D.primeros.erase (punta D)) (F : Fam) (t : Tipo) :
    ReinasPuente.Fondo.peso (pinta D F t) p =
      cruce (signo (D.famP p)) (signo (D.famP (D.par p))) := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  have hv := (datos.mp hd).1
  have hu := (mem_filter.mp hp).1
  have hn : ¬(p = .marca ∨ D.par p = .marca) := fun h => hne (unica hv hp h)
  obtain ⟨ha,hb⟩ := not_or.mp hn
  obtain ⟨he,hf⟩ := nudo hd hu ha
  obtain ⟨he',hf'⟩ := nudo hd (v_par hv hu).1 hb
  have ht : (pinta D F t).tipo p = .campo := by
    change (if p = .marca ∨ D.par p = .marca then t else D.tipo p) = .campo
    rw [if_neg hn]
    cases h : D.tipo p with
    | campo => rfl
    | identidad => exact (hn (hayMarca hv (datos.mp hd).2.2.2.2.1 hu h)).elim
  rw [ReinasPuente.Fondo.peso,if_pos ht,show (pinta D F t).par = D.par from rfl,
    otraFamilia F t ha,otraFamilia F t hb,he,he',if_pos rfl,one_mul,covarianza hf hf']

def enlace (D : Diagrama) (F : Fam) (t : Tipo) : ℝ :=
  if t = .campo then -campoTorres 1 (F,0) (eje D,0) else 1

theorem marcado (hd : D ∈ nudos g) (F : Fam) (t : Tipo) :
    ReinasPuente.Fondo.peso (pinta D F t) (punta D) = enlace D F t := by
  have hv := (datos.mp hd).1
  obtain ⟨_,he,hn,_⟩ := v_par hv ((marca_mem D).mpr (datos.mp hd).2.2.1)
  have hz := (otraFamilia (D:=D) F t hn).trans (vecino hd).2.1
  have ha : (pinta D F t).famP .marca = F := rfl
  have hb : (pinta D F t).tipo .marca = t := by simp [pinta]
  have hc : (pinta D F t).tipo (D.par .marca) = t := by simp [pinta,he]
  have hs : campoTorres 1 (eje D,0) (F,0) = campoTorres 1 (F,0) (eje D,0) := by
    simpa using (escalaCampo (n:=1) (by decide) (F,0) (eje D,0)).2
  have hpar : (pinta D F t).par = D.par := rfl
  unfold punta
  split <;> simp only [ReinasPuente.Fondo.peso,enlace,hpar,he,hb,hc,hz,ha,
    (vecino hd).2.2,show Puerto.marca.esNudo = false from rfl,
    reduceCtorEq,if_false,neg_one_mul,hs]

def amplitud (D : Diagrama) : ℝ :=
  1 / (D.m.factorial:ℝ) * (∏ i : Fin D.m, pesoNudo (D.puertos i)) * resto D

theorem separa (hd : D ∈ nudos g) (F : Fam) (t : Tipo) :
    escalar (pinta D F t) = amplitud D * enlace D F t / 2 := by
  obtain ⟨hv,_,hm,_,hq,_⟩ := datos.mp hd
  have he : (pinta D F t).primeros = D.primeros := by
    unfold primeros
    rw [soporte hm]
    rfl
  have hc : coef (pinta D F t) = resto D * enlace D F t := by
    rw [coef,he,← prod_erase_mul _ _ (enPunta hv hm),marcado hd]
    exact congrArg (· * enlace D F t) (prod_congr rfl fun _ hp => ordinario hd hp F t)
  rw [escalar,hc]
  change 1 / ((D.q.factorial:ℝ) * D.m.factorial) *
    ((∏ i : Fin D.m, pesoNudo (D.puertos i)) * ((1/2) * (resto D * enlace D F t))) = _
  rw [hq,Nat.factorial_zero,Nat.cast_one,one_mul,amplitud]
  ring

theorem terna (hd : D ∈ nudos g) :
    (∑ E ∈ variantes D, escalar E) = amplitud D / 4 := by
  have ht (F : Fam) : pinta D (eje D) .identidad ≠ pinta D F .campo := by
    intro h
    have he := congrArg (fun E : Diagrama => E.tipo .marca) h
    simp [pinta] at he
  have hn : pinta D .R .campo ≠ pinta D .C .campo := by
    intro h
    have he := congrArg Diagrama.marca h
    simp [pinta] at he
  have h := factorMarca (eje D) (vecino hd).1
  rw [variantes,sum_insert (by simp [ht]),sum_insert (by simp [hn]),sum_singleton,
    separa hd,separa hd,separa hd]
  simp only [enlace,reduceCtorEq,if_false,if_true]
  linear_combination amplitud D * h

/-- Una sola copia de cada lista coloreada y su pareo, con los retornos.
La suma de las tres opciones de la marca ya está incorporada. -/
theorem catalogo (g : ℕ) :
    (∑ D ∈ nudos g, escalar D) = ∑ E ∈ modelos g, amplitud E / 4 := by
  rw [← sum_fiberwise_of_maps_to (g:=base) (t:=modelos g)
    (fun D hd => mem_image.mpr ⟨D,hd,rfl⟩) escalar]
  refine sum_congr rfl fun E he => ?_
  rw [fibra he,terna (modelo he).1]

theorem firmaAxial (g : ℕ) :
    firma (g+2) = ((∑ E ∈ modelos (g+2), amplitud E / 4 : ℝ) : ℂ) := by
  rw [firma,catalogo]

/-- A partir de las listas normalizadas y una involución se recuperan
las ocho coordenadas del representante sin ninguna elección. -/
def arma (m : ℕ) (l : ℕ → ℕ) (F : ℕ → Fam) (σ : Puerto → Puerto) : Diagrama :=
  ⟨0,fun _ => ∅,m,F,l,some .R,σ,fun p => if σ p = p then .identidad else .campo⟩

theorem recupera (hd : D ∈ modelos g) : arma D.m D.puertos D.fam D.par = D := by
  obtain ⟨hh,hb⟩ := modelo hd
  obtain ⟨hv,_,hm,_,hq,_⟩ := datos.mp hh
  have ht : D.tipo .marca = .campo := by
    have he := congrArg (fun E : Diagrama => E.tipo .marca) hb
    simpa [base,pinta] using he.symm
  apply Diagrama.ext
  · exact hq.symm
  · funext i
    exact (v_dirs hv (i:=i) (by omega)).symm
  · rfl
  · rfl
  · rfl
  · have he := congrArg Diagrama.marca hb
    exact he
  · rfl
  funext p
  change (if D.par p = p then Tipo.identidad else Tipo.campo) = D.tipo p
  by_cases hp : p ∈ D.Puertos
  · rw [if_neg (v_par hv hp).2.2.1]
    cases h : D.tipo p with
    | campo => rfl
    | identidad =>
      rcases hayMarca hv hq hp h with rfl|h'
      · exact ht.symm.trans h
      have he := (v_par hv hp).2.2.2
      rw [h',ht,h] at he
      contradiction
  obtain ⟨ha,he⟩ := v_fuera hv hp
  rw [if_pos ha,he]

theorem inyectiva (hd : D ∈ modelos g) (he : E ∈ modelos g)
    (hm : D.m = E.m) (hl : D.puertos = E.puertos) (hf : D.fam = E.fam)
    (hp : D.par = E.par) : D = E := by
  exact (recupera hd).symm.trans ((show arma D.m D.puertos D.fam D.par =
    arma E.m E.puertos E.fam E.par by rw [hm,hl,hf,hp]).trans (recupera he))

theorem empareja (hd : D ∈ modelos g) : ReinasRecorte.Empareja D.Puertos D.par := by
  have hv := (datos.mp (modelo hd).1).1
  constructor
  · intro p hp
    obtain ⟨h₁,h₂,h₃,_⟩ := v_par hv hp
    exact ⟨h₁,h₂,h₃⟩
  · exact fun p hp => (v_fuera hv hp).1

/-- A la inversa, todo pareo conexo de la valencia requerida aparece.
No se exige que los dos extremos estén en nudos distintos. -/
theorem realiza {m : ℕ} {l : ℕ → ℕ} {F : ℕ → Fam} {σ : Puerto → Puerto}
    (hl : ∀ i < m, 3 ≤ l i) (hn : ∀ i, m ≤ i → l i = 0 ∧ F i = .R)
    (hf : ∀ i : Fin m, Ax (F i)) (hg : (∑ i ∈ range m, l i) + 1 = 2*(g+m))
    (hp : ReinasRecorte.Empareja (arma m l F σ).Puertos σ)
    (hc : (arma m l F σ).Conexo) : arma m l F σ ∈ modelos g := by
  let D := arma m l F σ
  have hv : D.Valido := by
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i),fun _ _ => rfl,hl,hn,?_,?_,?_,?_⟩
    · intro G h
      exact Or.inl (Option.some.inj h).symm
    · intro p h
      obtain ⟨ha,hb,hc'⟩ := hp.1 p h
      refine ⟨ha,hb,hc',?_⟩
      change (if σ (σ p) = σ p then Tipo.identidad else Tipo.campo) = _
      rw [if_neg (hp.1 _ ha).2.2]
      change Tipo.campo = (if σ p = p then Tipo.identidad else Tipo.campo)
      rw [if_neg hc']
    · intro p h
      have hh := hp.2 p h
      exact ⟨hh,by simp [D,arma,hh]⟩
    · intro p h ht
      change (if σ p = p then Tipo.identidad else Tipo.campo) = .identidad at ht
      rw [if_neg (hp.1 _ h).2.2] at ht
      contradiction
  have hq : D.q = 0 := rfl
  have hm : D.marca.isSome := rfl
  have hk : D.coste = (g:ℤ) := by
    have he := pares hv
    rw [puertos hq hm] at he
    change (∑ i ∈ range m, l i) + 1 = _ at he
    rw [costePares hv hq hm,show D.m = m from rfl]
    omega
  have hd : D ∈ nudos g := datos.mpr ⟨hv,hc,hm,hk,hq,hf⟩
  have ht : D.tipo .marca = .campo := by
    change (if σ .marca = .marca then Tipo.identidad else Tipo.campo) = .campo
    rw [if_neg (hp.1 _ ((marca_mem D).mpr hm)).2.2]
  refine mem_image.mpr ⟨D,hd,?_⟩
  have hr := restaura hd
  rw [ht] at hr
  exact hr


/-- Sin denominadores, cada par entre nudos aporta 3 o −1. -/
def cuenta (D : Diagrama) : ℤ :=
  ∏ p ∈ D.primeros.erase (punta D), if D.famP p = D.famP (D.par p) then 3 else -1

theorem entero (hd : D ∈ nudos g) :
    resto D = (cuenta D : ℝ) / 4 ^ (g+D.m-1) := by
  obtain ⟨hv,_,hm,hg,hq,_⟩ := datos.mp hd
  have he := costePares hv hq hm
  have hc : (D.primeros.erase (punta D)).card = g+D.m-1 := by
    rw [card_erase_of_mem (enPunta hv hm)]
    omega
  rw [resto,cuenta,Int.cast_prod,← hc,← prod_const,← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hn,hp⟩ := mem_erase.mp hp
  have hu := (mem_filter.mp hp).1
  have h : ¬(p = .marca ∨ D.par p = .marca) := fun h => hn (unica hv hp h)
  have hF := (nudo hd hu (not_or.mp h).1).2
  have hG := (nudo hd (v_par hv hu).1 (not_or.mp h).2).2
  rw [← covarianza hF hG]
  unfold Ax at hF hG
  by_cases heq : D.famP p = D.famP (D.par p)
  · simp [campoTorres,heq,hG]
  · norm_num [campoTorres,hF,hG,heq]

def saldo (m a : ℕ) : ℤ :=
  ∑ D ∈ modelos 2 with D.m = m ∧ D.puertos 0 = a, cuenta D

theorem porPerfil (hd : D ∈ nudos 2) :
    amplitud D / 4 =
      (if D.m = 1 ∧ D.puertos 0 = 5 then (cuenta D : ℝ) else 0) / 320 -
      (if D.m = 2 ∧ D.puertos 0 = 3 then (cuenta D : ℝ) else 0) / 6144 -
      (if D.m = 2 ∧ D.puertos 0 = 4 then (cuenta D : ℝ) else 0) / 6144 +
      (if D.m = 3 ∧ D.puertos 0 = 3 then (cuenta D : ℝ) else 0) / 165888 := by
  rw [amplitud,entero hd,Fin.prod_univ_eq_prod_range (fun k => pesoNudo (D.puertos k)) D.m]
  rcases perfiles hd with ⟨hm,ha⟩|⟨hm,ha,hb⟩|⟨hm,ha,hb⟩|⟨hm,ha,hb,hc⟩
  · norm_num [hm,ha,prod_range_succ,pesoNudo,Nat.factorial]
    ring
  · norm_num [hm,ha,hb,prod_range_succ,pesoNudo,Nat.factorial]
    ring
  · norm_num [hm,ha,hb,prod_range_succ,pesoNudo,Nat.factorial]
    ring
  · norm_num [hm,ha,hb,hc,prod_range_succ,pesoNudo,Nat.factorial]
    ring

theorem firmaDos :
    firma 2 = (((saldo 1 5 : ℝ)/320 - (saldo 2 3 : ℝ)/6144 -
      (saldo 2 4 : ℝ)/6144 + (saldo 3 3 : ℝ)/165888 : ℝ) : ℂ) := by
  change ((∑ E ∈ nudos 2, escalar E : ℝ) : ℂ) = _
  rw [catalogo]
  apply congrArg Complex.ofReal
  have aux (P : Prop) [Decidable P] (z : ℤ) :
      ((if P then z else 0 : ℤ) : ℝ) = if P then (z:ℝ) else 0 := by
    by_cases h : P <;> simp [h]
  simp only [saldo,Int.cast_sum,sum_filter,aux,sum_div,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun E he => porPerfil (modelo he).1

theorem dosDeRecuentos (h₅ : saldo 1 5 = 270) (h₃₄ : saldo 2 3 = 4704)
    (h₄₃ : saldo 2 4 = 4704) (h₃₃₃ : saldo 3 3 = 104976) :
    firma 2 = -7/128 := by
  rw [firmaDos,h₅,h₃₄,h₄₃,h₃₃₃]
  norm_num

end
end ReinasC2Comparacion.Catalogo
