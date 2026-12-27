import ReinasEtiquetas.Ejes

/-! B5. En el catálogo físico de un sitio sin nudos, la pareja
de la fila determina el diagrama entero, incluidas las entradas
fuera de los puertos. Cada diagrama tiene dos inserciones. -/
namespace ReinasCatalogo.Uno
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasRamas ReinasFisica ReinasFisica.UnSitio
open ReinasEtiquetas.Ejes (importe sitioUnico cuartico)
noncomputable section
section Trabajo
section Catalogo

set_option maxHeartbeats 700000
set_option maxRecDepth 2500

inductive Pareo where
  | ejes | diferencia | suma
  deriving DecidableEq, Fintype

def pareja : Pareo → Fam → Fam
  | .ejes, .R => .C
  | .ejes, .C => .R
  | .ejes, .D => .A
  | .ejes, .A => .D
  | .diferencia, .R => .D
  | .diferencia, .D => .R
  | .diferencia, .C => .A
  | .diferencia, .A => .C
  | .suma, .R => .A
  | .suma, .A => .R
  | .suma, .C => .D
  | .suma, .D => .C

theorem vuelve (p : Pareo) (F : Fam) : pareja p (pareja p F) = F ∧ pareja p F ≠ F := by
  cases p <;> cases F <;> decide

theorem tres (g : Fam → Fam) (hi : ∀ F, g (g F) = F) (hn : ∀ F, g F ≠ F) :
    ∃ p, g = pareja p := by
  have paso (F G H : Fam) (hr : g .R = F) (h₁ : G ≠ .R) (h₂ : G ≠ F)
      (he : ∀ J : Fam, J ≠ .R → J ≠ F → J ≠ G → J = H) : g G = H := by
    refine he _ ?_ ?_ (hn G)
    · intro e
      apply h₂
      rw [← hi G,e,hr]
    · intro e
      apply h₁
      exact (hi G).symm.trans ((congrArg g (e.trans hr.symm)).trans (hi .R))
  have rev {F G} (he : g F = G) : g G = F := by rw [← he,hi]
  cases hr : g .R with
  | R => exact (hn .R hr).elim
  | C =>
    have hx := paso .C .D .A hr (by decide) (by decide) (by decide)
    exact ⟨.ejes,funext fun F => by cases F; exact hr; exact rev hr; exact hx; exact rev hx⟩
  | D =>
    have hx := paso .D .C .A hr (by decide) (by decide) (by decide)
    exact ⟨.diferencia,funext fun F => by cases F; exact hr; exact hx; exact rev hr; exact rev hx⟩
  | A =>
    have hx := paso .A .C .D hr (by decide) (by decide) (by decide)
    exact ⟨.suma,funext fun F => by cases F; exact hr; exact hx; exact rev hx; exact rev hr⟩

def boca := Puerto.sitio 0

def enlaza (p : Pareo) : Puerto → Puerto
  | .sitio 0 F => boca (pareja p F)
  | a => a

def clase : Puerto → Tipo
  | .sitio 0 _ => .campo
  | _ => .identidad

def red (p : Pareo) : Diagrama where
  q := 1
  dirs i := if i = 0 then univ else ∅
  m := 0
  fam _ := .R
  puertos _ := 0
  marca := none
  par := enlaza p
  tipo := clase

theorem puerto (p : Pareo) (F : Fam) : boca F ∈ (red p).Puertos :=
  (sitio_mem _ _ _).mpr ⟨show 0 < 1 by decide,by simp [red]⟩

theorem todos (p : Pareo) {a : Puerto} (ha : a ∈ (red p).Puertos) :
    ∃ F, a = boca F := by
  cases a with
  | marca => simp [marca_mem,red] at ha
  | nudo k t => simp [nudo_mem,red] at ha
  | sitio i F =>
    have hi : i < 1 := ((sitio_mem _ _ _).mp ha).1
    exact ⟨F,by rw [show i = 0 by omega]; rfl⟩

theorem valida (p : Pareo) : (red p).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 1 at hi
    right
    rw [show i = 0 by omega]
    change (if (0:ℕ) = 0 then (univ : Finset Fam) else ∅).card = 4
    decide
  · intro i hi
    change 1 ≤ i at hi
    simp [red,show i ≠ 0 by omega]
  · intro k hk
    exact (Nat.not_lt_zero _ hk).elim
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro F hF
    change (none : Option Fam) = some F at hF
    contradiction
  · intro a ha
    obtain ⟨F,rfl⟩ := todos p ha
    exact ⟨puerto p (pareja p F),congrArg boca (vuelve p F).1,
      fun e => (vuelve p F).2 (Puerto.sitio.inj e).2,rfl⟩
  · intro a ha
    cases a with
    | sitio i F =>
      cases i with
      | zero => exact (ha (puerto p F)).elim
      | succ i => exact ⟨rfl,rfl⟩
    | nudo => exact ⟨rfl,rfl⟩
    | marca => exact ⟨rfl,rfl⟩
  · intro a ha
    obtain ⟨F,rfl⟩ := todos p ha
    intro ht
    change Tipo.campo = Tipo.identidad at ht
    contradiction

theorem conexa (p : Pareo) : (red p).Conexo := by
  refine ⟨⟨_,puerto p .R⟩,?_⟩
  rintro T _ ⟨a,ha,ht⟩ b hb
  obtain ⟨F,rfl⟩ := todos p ha
  obtain ⟨G,rfl⟩ := todos p hb
  exact ht

def segunda : Pareo → Fam
  | .ejes => .D
  | _ => .C

theorem parInicial (p : Pareo) : (red p).primeros = {boca .R,boca (segunda p)} := by
  cases p <;> decide

theorem enlacesRed (p : Pareo) : enlaces (red p) = (red p).primeros := by
  ext a
  have he : a ∈ (red p).Puertos → (red p).tipo a = .campo := by
    intro ha
    obtain ⟨F,rfl⟩ := todos p ha
    rfl
  simp only [enlaces,Diagrama.primeros,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,he h.1,h.2⟩⟩

theorem kRed (p : Pareo) : (red p).k = 2 := by
  change (enlaces (red p)).card = 2
  rw [enlacesRed,parInicial]
  cases p <;> decide

theorem fRed (p : Pareo) : (red p).f = 0 := by
  simp [Diagrama.f,red]

theorem costeRed (p : Pareo) : (red p).coste = 1 := by
  have hr := Primera.rangoUno (D:=red p) (show 1 ≤ 1 from le_rfl)
  rw [Diagrama.coste,hr,fRed,kRed]
  norm_num [Diagrama.xb,red]

def catalogo := (lista Ordinarios.referencia).filter fun D => D.m = 0

theorem pertenece (p : Pareo) : red p ∈ catalogo := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
  apply ((sumasFinitas 1 Ordinarios.referencia).1.choose_spec.1 _).mpr
  exact ⟨valida p,conexa p,rfl,by simpa using costeRed p⟩

theorem forma (p : Pareo) : Forma (red p) := formaLista (mem_filter.mp (pertenece p)).1

theorem opciones (p : Pareo) : permitidos (red p) = {boca .R,boca (segunda p)} := by
  rw [sinLibres (forma p) (fRed p),enlacesRed,parInicial]

end Catalogo

section Clasificacion

variable {D : Diagrama}

theorem familias (h : D ∈ catalogo) : D.dirs 0 = univ := by
  obtain ⟨hd,hm⟩ := mem_filter.mp h
  have hc : (D.dirs 0).card = 4 := by
    rcases formas (formaLista hd) with h|h
    · exact h.2.2
    · have := h.1; omega
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [hc]; decide)

theorem dentro (h : D ∈ catalogo) (F : Fam) : boca F ∈ D.Puertos := by
  have hf := formaLista (mem_filter.mp h).1
  exact (sitio_mem _ _ _).mpr ⟨by rw [hf.uno]; decide,by rw [familias h]; exact mem_univ _⟩

def lee (D : Diagrama) (F : Fam) : Fam := D.famP (D.par (boca F))

theorem enlace (h : D ∈ catalogo) (F : Fam) :
    D.par (boca F) = boca (lee D F) ∧ D.tipo (boca F) = .campo := by
  obtain ⟨hd,hm⟩ := mem_filter.mp h
  have hf := formaLista hd
  have hp := dentro h F
  obtain ⟨hb,_,hn,_⟩ := v_par hf.valida hp
  have he := sitioUnico hf hm hb
  refine ⟨he,?_⟩
  cases ht : D.tipo (boca F) with
  | campo => rfl
  | identidad =>
    have hg : D.famP (D.par (boca F)) = F := (v_ident hf.valida hp ht).1
    exact (hn (he.trans (congrArg boca hg))).elim

theorem involucion (h : D ∈ catalogo) : ∃ p, lee D = pareja p := by
  have hf := formaLista (mem_filter.mp h).1
  apply tres
  · intro F
    have he := (v_par hf.valida (dentro h F)).2.1
    rw [(enlace h F).1,(enlace h (lee D F)).1] at he
    exact (Puerto.sitio.inj he).2
  · intro F e
    exact (v_par hf.valida (dentro h F)).2.2.1 ((enlace h F).1.trans (congrArg boca e))

/-- La correspondencia incluye la normalización de los sitios y nudos
inactivos y de los valores del emparejamiento fuera de los puertos. -/
theorem cubre (h : D ∈ catalogo) : ∃ p, red p = D := by
  obtain ⟨p,hp⟩ := involucion h
  obtain ⟨hd,hm⟩ := mem_filter.mp h
  have hf := formaLista hd
  have H (a : Puerto) : D.par a = (red p).par a ∧ D.tipo a = (red p).tipo a := by
    by_cases ha : a ∈ D.Puertos
    · obtain ⟨F,rfl⟩ : ∃ F, a = boca F := ⟨_,sitioUnico hf hm ha⟩
      obtain ⟨he,ht⟩ := enlace h F
      rw [hp] at he
      exact ⟨he,ht⟩
    have hb : a ∉ (red p).Puertos := by
      intro hb
      obtain ⟨F,rfl⟩ := todos p hb
      exact ha (dentro h F)
    obtain ⟨hp₁,ht₁⟩ := v_fuera hf.valida ha
    obtain ⟨hp₂,ht₂⟩ := v_fuera (valida p) hb
    exact ⟨hp₁.trans hp₂.symm,ht₁.trans ht₂.symm⟩
  have norm (k : ℕ) : D.puertos k = 0 ∧ D.fam k = .R :=
    v_norm hf.valida (by omega)
  refine ⟨p,Eq.symm ?_⟩
  refine Diagrama.ext hf.uno ?_ hm (funext fun k => (norm k).2) (funext fun k => (norm k).1)
    hf.vacio (funext fun a => (H a).1) (funext fun a => (H a).2)
  funext i
  by_cases hi : i = 0
  · subst i
    exact familias h
  have hi' : D.q ≤ i := by have := hf.uno; omega
  rw [v_dirs hf.valida hi']
  simp [red,hi]

theorem inyectiva : Function.Injective red := by
  intro p q h
  have he : pareja p .R = pareja q .R := congrArg (fun D => lee D .R) h
  cases p <;> cases q <;> simp [pareja] at he ⊢

theorem biyeccion (f : Diagrama → ℂ) :
    (∑ D ∈ catalogo, f D) = ∑ p : Pareo, f (red p) := by
  symm
  refine sum_bij (fun p _ => red p) (fun p _ => pertenece p)
    (fun _ _ _ _ h => inyectiva h) ?_ (fun _ _ => rfl)
  intro D hD
  obtain ⟨p,hp⟩ := cubre hD
  exact ⟨p,mem_univ p,hp⟩

theorem cantidad : catalogo.card = 3 := by
  classical
  have he : catalogo = univ.image red := by
    ext D
    rw [mem_image]
    exact ⟨fun h => by obtain ⟨p,hp⟩ := cubre h; exact ⟨p,mem_univ _,hp⟩,
      fun ⟨p,_,hp⟩ => hp ▸ pertenece p⟩
  rw [he,card_image_of_injective _ inyectiva]
  decide

end Clasificacion

section Cuenta
open scoped Classical

theorem valor (p : Pareo) (v a : Puerto) (hv : v ∈ permitidos (red p))
    (ha : (red p).primeros.erase v = {a}) :
    importe (red p) v =
      if Extremos.eje ((red p).famP a) ∧ Extremos.eje ((red p).famP ((red p).par a))
      then -(1/4) else 0 := by
  obtain ⟨b,hb,he⟩ := cuartico (forma p) rfl hv
  have hx : b = a := singleton_inj.mp (hb.symm.trans ha)
  subst b
  exact he

/-- En la lista original hay una sola contribución no nula. La elección
es el puerto de la diagonal de diferencia en el pareo de los dos ejes. -/
theorem individual {D : Diagrama} (hD : D ∈ catalogo) {v : Puerto} (hv : v ∈ permitidos D) :
    importe D v = if D = red .ejes ∧ v = boca .D then -(1/4) else 0 := by
  obtain ⟨p,rfl⟩ := cubre hD
  have he : red p = red .ejes ↔ p = .ejes := inyectiva.eq_iff
  simp only [he]
  have hv' := hv
  rw [opciones,mem_insert,mem_singleton] at hv'
  rcases hv' with rfl|rfl
  · have ha : (red p).primeros.erase (boca .R) = {boca (segunda p)} := by
      rw [parInicial]
      cases p <;> decide
    rw [valor p _ _ hv ha]
    cases p <;> simp [Extremos.eje,Diagrama.famP,red,boca,segunda,enlaza,pareja]
  have ha : (red p).primeros.erase (boca (segunda p)) = {boca .R} := by
    rw [parInicial]
    cases p <;> decide
  rw [valor p _ _ hv ha]
  cases p <;> simp [Extremos.eje,Diagrama.famP,red,boca,segunda,enlaza,pareja]

theorem dosPuertos (p : Pareo) :
    (∑ v ∈ permitidos (red p), importe (red p) v) =
      if p = .ejes then -(1/4) else 0 := by
  have hn : boca .R ≠ boca (segunda p) := by cases p <;> decide
  have hv : boca .R ∈ permitidos (red p) := by rw [opciones]; exact mem_insert_self _ _
  have hw : boca (segunda p) ∈ permitidos (red p) := by rw [opciones]; simp
  have he : red p = red .ejes ↔ p = .ejes := inyectiva.eq_iff
  rw [opciones,sum_pair hn,individual (pertenece p) hv,individual (pertenece p) hw]
  simp only [he]
  cases p <;> simp [boca,segunda]

theorem seis : (∑ D ∈ catalogo, (permitidos D).card) = 6 := by
  have he (D) (h : D ∈ catalogo) : (permitidos D).card = 2 := by
    obtain ⟨p,rfl⟩ := cubre h
    exact dosElecciones (forma p) (fRed p)
  rw [sum_congr rfl he,sum_const,cantidad,smul_eq_mul]

/-- Suma de los tres diagramas físicos y de sus seis posibles inserciones.
Sólo sobrevive la inserción entre las dos diagonales del pareo axial. -/
theorem exacta :
    (∑ D ∈ lista Ordinarios.referencia with D.m = 0,
      ∑ v ∈ permitidos D, importe D v) = -(1/4 : ℂ) := by
  change (∑ D ∈ catalogo, ∑ v ∈ permitidos D, importe D v) = _
  rw [biyeccion,sum_congr rfl (fun p _ => dosPuertos p)]
  simp

theorem sinNudos (T : Tablero) :
    (∑ D ∈ lista T with D.m = 0, ∑ v ∈ permitidos D, importe D v) = -(1/4 : ℂ) := by
  rw [listaUnica T Ordinarios.referencia,exacta]

theorem resta :
    ReinasEtiquetas.Ejes.constante = -(1/4 : ℂ) +
      ∑ D ∈ lista Ordinarios.referencia with D.m = 1, ∑ v ∈ permitidos D, importe D v := by
  have he : (lista Ordinarios.referencia).filter (fun D => ¬ D.m = 0) =
      (lista Ordinarios.referencia).filter (fun D => D.m = 1) := by
    refine filter_congr fun D hD => ?_
    rcases formas (formaLista hD) with ⟨hm,_⟩|⟨hm,_⟩ <;> omega
  rw [ReinasEtiquetas.Ejes.constante,← sum_filter_add_sum_filter_not
    (lista Ordinarios.referencia) (fun D => D.m = 0),exacta,he]

end Cuenta

end Trabajo
end
end ReinasCatalogo.Uno
