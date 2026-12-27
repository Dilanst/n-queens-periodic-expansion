import ReinasC2Articulo

/-! Fondo de enlace.tex. Al retirar el puerto marcado se conservan los pesos
y las listas del artículo. Todas las patas proceden de los nudos libres. -/
namespace ReinasC2Filas.Vacio
open Finset ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios
open ReinasRecorte hiding bruto
open ReinasC2Conjunto.Marca
open ReinasPuente.Fondo (Ax esAxial hayMarca escalar marcaPeso)
open ReinasC2Comparacion.Catalogo (signo covarianza)
open ReinasC2Conjunto.Puertos (alCatalogo aWick envia recibe ida vuelta directa inversa)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3200
variable {m g : ℕ} {D : Diagrama}

def figuras (g : ℕ) := (ReinasC2Articulo.Fondo.libres g).filter
  fun D => ∀ i : Fin D.m, Ax (D.fam i)

theorem datos : D ∈ figuras g ↔ D.Valido ∧ D.Conexo ∧ D.marca = none ∧
    D.coste = (g:ℤ) ∧ D.q = 0 ∧ ∀ i : Fin D.m, Ax (D.fam i) := by
  simp only [figuras,mem_filter,ReinasC2Articulo.Fondo.caracterizacion,and_assoc]

theorem axiales (g : ℕ) : ReinasC2Articulo.Fondo.vacio g = ∑ D ∈ figuras g, escalar D := by
  symm
  apply sum_subset (filter_subset _ _)
  intro D hd hx
  obtain ⟨hv,_,_,_,hq⟩ := (ReinasC2Articulo.Fondo.caracterizacion g D).mp hd
  have he : ReinasPuente.Fondo.coef D = 0 := by
    by_contra hh
    exact hx (mem_filter.mpr ⟨hd,esAxial hv hq hh⟩)
  simp [escalar,he]

theorem campo (hv : D.Valido) (hq : D.q = 0) (hm : D.marca = none)
    {p : Puerto} (hp : p ∈ D.Puertos) : D.tipo p = .campo := by
  have hn : Puerto.marca ∉ D.Puertos := by simp [marca_mem,hm]
  cases h : D.tipo p with
  | campo => rfl
  | identidad =>
    rcases hayMarca hv hq hp h with rfl|e
    · exact (hn hp).elim
    exact (hn (e ▸ (v_par hv hp).1)).elim

theorem gradoFisico (hv : D.Valido) (hq : D.q = 0) (hm : D.marca = none) :
    D.coste = (D.primeros.card : ℤ) - D.m := by
  have hk : D.k = D.primeros.card := by
    rw [← fa_card_campo,filter_true_of_mem (fun p (hp : p ∈ D.primeros) => campo hv hq hm (mem_filter.mp hp).1)]
  have hr := rd_rango_le D
  have hf : D.f = D.m := by simp [f,hq]
  have hb : D.xb = 0 := by simp [xb,hm]
  unfold Diagrama.coste
  omega

def plano (x : Lista m) (τ : Puerto → Puerto) : Diagrama :=
  ⟨0,fun _ => ∅,m,colores x,valencias x,none,τ,fun p => if τ p = p then .identidad else .campo⟩

theorem recupera (hd : D ∈ figuras g) : plano (perfil D).2 D.par = D := by
  obtain ⟨hv,_,hm,_,hq,hf⟩ := datos.mp hd
  apply Diagrama.ext
  · exact hq.symm
  · funext i
    exact (v_dirs hv (i:=i) (by omega)).symm
  · rfl
  · change colores (perfil D).2 = D.fam
    funext i
    by_cases hi : i < D.m
    · have hi' : D.fam i = .R ∨ D.fam i = .C := hf ⟨i,hi⟩
      rcases hi' with he|he <;> simp [colores,perfil,hi,familia,he,show Fam.C ≠ Fam.R by decide]
    simp only [colores,perfil,dif_neg hi,(v_norm hv (le_of_not_gt hi)).2]
  · change valencias (perfil D).2 = D.puertos
    funext i
    by_cases hi : i < D.m
    · simp only [valencias,perfil,dif_pos hi,aridad]
      exact Nat.sub_add_cancel (v_puertos hv hi)
    simp only [valencias,perfil,dif_neg hi,(v_norm hv (le_of_not_gt hi)).1]
  · exact hm.symm
  · rfl
  funext p
  change (if D.par p = p then Tipo.identidad else Tipo.campo) = D.tipo p
  by_cases hp : p ∈ D.Puertos
  · rw [if_neg (v_par hv hp).2.2.1,campo hv hq hm hp]
  obtain ⟨ha,he⟩ := v_fuera hv hp
  rw [if_pos ha,he]

abbrev Patas (x : Lista m) := Σ i : Fin m, Fin (aridad (x i))
abbrev nP (x : Lista m) := Fintype.card (Patas x)
def enumera (x : Lista m) : Patas x ≃ Fin (nP x) := Fintype.equivFin _
def nodo (x : Lista m) (p : Fin (nP x)) := ((enumera x).symm p).1
def pendienteP (x : Lista m) (p : Fin (nP x)) := signo (familia (x (nodo x p)).2)
def B (x : Lista m) (p q : Fin (nP x)) := nodo x p = nodo x q
def F (x : Lista m) (p q : Fin (nP x)) := Wick.cruce (pendienteP x p) (pendienteP x q)

variable (x : Lista m)
theorem sobre : Function.Surjective (nodo x) := by
  intro i
  exact ⟨enumera x ⟨i,⟨0,by unfold aridad; omega⟩⟩,by simp [nodo]⟩

theorem numero : nP x = grado x + 2*m := by
  have e (i : Nudo) : aridad i = exceso i + 2 := rfl
  simp only [nP,Patas,Fintype.card_sigma,Fintype.card_fin,e,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,grado]
  ring

def rotula (p : Patas x) : (plano x id).Puertos :=
  ⟨.nudo p.1 p.2,(nudo_mem _ _ _).mpr ⟨p.1.isLt,by
    change p.2.val < valencias x p.1
    rw [valencias,dif_pos p.1.isLt]
    exact p.2.isLt⟩⟩

theorem biyeccion : Function.Bijective (rotula x) := by
  constructor
  · intro p q h
    have he : Puerto.nudo p.1 p.2 = Puerto.nudo q.1 q.2 := congrArg Subtype.val h
    exact Option.some.inj (ReinasC2Conjunto.Marca.distinto x (show
      ReinasC2Conjunto.Marca.puerto x (some p) = ReinasC2Conjunto.Marca.puerto x (some q) from he))
  · rintro ⟨p,hp⟩
    cases p with
    | marca => simp [marca_mem,plano] at hp
    | sitio i f => exact absurd ((sitio_mem _ _ _).mp hp).1 (Nat.not_lt_zero i)
    | nudo i j =>
      obtain ⟨hi,hj⟩ := (nudo_mem _ _ _).mp hp
      change i < m at hi
      change j < valencias x i at hj
      rw [valencias,dif_pos hi] at hj
      exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,rfl⟩

def u : Fin (nP x) ≃ (plano x id).Puertos :=
  (enumera x).symm.trans (Equiv.ofBijective _ (biyeccion x))

theorem extremos (p q : Fin (nP x)) :
    B x p q ↔ (u x p).val.vertice = (u x q).val.vertice := by
  change nodo x p = nodo x q ↔ Vertice.nudo (nodo x p) = Vertice.nudo (nodo x q)
  simp [Fin.ext_iff]

theorem cuenta (τ : Puerto → Puerto) : (plano x τ).Puertos.card = grado x + 2*m := by
  have h := Fintype.card_congr (u x)
  rw [Fintype.card_fin,Fintype.card_coe] at h
  exact h.symm.trans (numero x)

theorem contenido (hd : D ∈ figuras g) :
    perfil D ∈ (range (2*g+1)).sigma (fun k => listas k (2*g)) := by
  obtain ⟨hv,_,hm,hg,hq,_⟩ := datos.mp hd
  have he := cuenta (perfil D).2 D.par
  rw [recupera hd,ReinasC2Comparacion.Catalogo.pares hv] at he
  have h := gradoFisico hv hq hm
  have ho : (perfil D).1 = D.m := rfl
  have hi : (perfil D).2 ∈ listas (perfil D).1 (2*g) := enLista.mpr (by omega)
  exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (longitud hi)),hi⟩

def bloqueD (g : ℕ) (x : Lista m) := (figuras g).filter fun D => perfil D = ⟨m,x⟩

theorem recuperacionD (hd : D ∈ bloqueD g x) : plano x D.par = D := by
  obtain ⟨hv,he⟩ := mem_filter.mp hd
  have hh := recupera hv
  rw [he] at hh
  exact hh

theorem inscrito (hx : x ∈ listas m (2*g))
    {τ : Puerto → Puerto} (hp : Empareja (plano x id).Puertos τ)
    (hc : (plano x τ).Conexo) : plano x τ ∈ bloqueD g x := by
  let D := plano x τ
  have hv : D.Valido := by
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i),fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < m at hi
      change 3 ≤ valencias x i
      rw [valencias,dif_pos hi,aridad]
      omega
    · intro i hi
      change m ≤ i at hi
      change valencias x i = 0 ∧ colores x i = .R
      simp [valencias,colores,not_lt.mpr hi]
    · intro G h
      cases h
    · intro p h
      obtain ⟨ha,hb,hn⟩ := hp.1 p h
      refine ⟨ha,hb,hn,?_⟩
      change (if τ (τ p) = τ p then Tipo.identidad else Tipo.campo) = _
      rw [if_neg (hp.1 _ ha).2.2]
      change Tipo.campo = (if τ p = p then Tipo.identidad else Tipo.campo)
      rw [if_neg hn]
    · intro p h
      have hh := hp.2 p h
      exact ⟨hh,by simp [D,plano,hh]⟩
    · intro p h ht
      change (if τ p = p then Tipo.identidad else Tipo.campo) = .identidad at ht
      rw [if_neg (hp.1 _ h).2.2] at ht
      contradiction
  refine mem_filter.mpr ⟨datos.mpr ⟨hv,hc,rfl,?_,rfl,?_⟩,leePerfil x τ⟩
  · have h := cuenta x τ
    rw [enLista.mp hx, ReinasC2Comparacion.Catalogo.pares hv] at h
    change 2 * (plano x τ).primeros.card = 2*g + 2*m at h
    rw [gradoFisico hv rfl rfl]
    change ((plano x τ).primeros.card:ℤ) - m = _
    omega
  · intro i
    change Ax (colores x i)
    rw [colores,dif_pos (show i.val < m from i.isLt)]
    unfold familia
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem emparejado (hd : D ∈ bloqueD g x) :
    Empareja (plano x id).Puertos D.par ∧ (plano x D.par).Conexo := by
  obtain ⟨hv,hc,_⟩ := datos.mp (mem_filter.mp hd).1
  change Empareja (plano x D.par).Puertos D.par ∧ _
  rw [recuperacionD x hd]
  refine ⟨⟨?_,fun p hp => (v_fuera hv hp).1⟩,hc⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃,_⟩ := v_par hv hp
  exact ⟨h₁,h₂,h₃⟩

theorem primera (hd : D ∈ figuras g) :
    (∏ p ∈ D.primeros, Wick.cruce (signoP D p) (signoP D (D.par p))) =
    ReinasPuente.Fondo.coef D := by
  obtain ⟨hv,_,hm,_,hq,hf⟩ := datos.mp hd
  have ha (p : Puerto) (hp : p ∈ D.Puertos) :
      p ≠ .marca ∧ p.esNudo = true ∧ Ax (D.famP p) := by
    cases p with
    | sitio i j => exact ((Nat.not_lt_zero _) (hq ▸ ((sitio_mem _ _ _).mp hp).1)).elim
    | marca => simp [marca_mem,hm] at hp
    | nudo i j => exact ⟨by simp,rfl,hf ⟨i,((nudo_mem D i j).mp hp).1⟩⟩
  refine prod_congr rfl fun p hp => ?_
  have hh := (mem_filter.mp hp).1
  obtain ⟨h1,h2,h3⟩ := ha p hh
  obtain ⟨k1,k2,k3⟩ := ha _ (v_par hv hh).1
  simp only [signoP,if_neg h1,if_neg k1,ReinasPuente.Fondo.peso,campo hv hq hm hh,
    h2,k2,if_true,one_mul,covarianza h3 k3]

theorem sumaPareos (hx : x ∈ listas m (2*g)) (a : Fin (nP x)) :
    (∑ σ ∈ Wick.conexos (B x) a univ, Wick.valor (F x) univ σ) =
    ∑ D ∈ bloqueD g x, ReinasPuente.Fondo.coef D := by
  let fn := fun σ => plano x (alCatalogo (u x) σ)
  have dest (σ) (hs : σ ∈ Wick.conexos (B x) a univ) : fn σ ∈ bloqueD g x := by
    obtain ⟨hp,hc⟩ := mem_filter.mp hs
    refine inscrito x hx (envia (u x) hp) ?_
    exact (ReinasC2Conjunto.Puertos.conexo (D:=fn σ) (B:=B x) (u x) a
      (extremos x) hp (ida (u x) σ)).mp hc
  refine sum_bij' (fun σ _ => fn σ) (fun D _ => aWick (u x) D.par)
    dest ?_ ?_ ?_ ?_
  · intro D hd
    obtain ⟨hp,hc⟩ := emparejado x hd
    have hw := recibe (u x) hp
    exact mem_filter.mpr ⟨hw,(ReinasC2Conjunto.Puertos.conexo (D:=plano x D.par)
      (B:=B x) (u x) a (extremos x) hw (vuelta (u x) hp)).mpr hc⟩
  · intro σ _
    exact directa (u x) σ
  · intro D hd
    change plano x (alCatalogo (u x) (aWick (u x) D.par)) = D
    rw [inversa (u x) (emparejado x hd).1,recuperacionD x hd]
  intro σ hs
  have he : pendienteP x = fun i => signoP (fn σ) (u x i).val := by
    funext i
    obtain ⟨⟨j,t⟩,rfl⟩ := (enumera x).surjective i
    change signo (familia (x ((enumera x).symm (enumera x ⟨j,t⟩)).1).2) =
      signoP (fn σ) (rotula x ((enumera x).symm (enumera x ⟨j,t⟩))).val
    simp [signoP,rotula,fn,plano,famP,colores]
  unfold F
  rw [he]
  exact (cambiaOrden (D:=fn σ) (u x) (mem_filter.mp hs).1 (ida (u x) σ)).trans
    (primera (mem_filter.mp (dest σ hs)).1)

theorem valorPerfilD (hd : D ∈ figuras g) :
    escalar D = (precio (perfil D).2 * ReinasPuente.Fondo.coef D) / (perfil D).1.factorial := by
  obtain ⟨hv,_,hm,_,hq,_⟩ := datos.mp hd
  have hc : precio (perfil D).2 = ∏ i : Fin D.m, pesoNudo (D.puertos i) := by
    refine prod_congr rfl fun i _ => ?_
    change pesoNudo (D.puertos i - 3 + 3) = _
    rw [Nat.sub_add_cancel (v_puertos hv i.isLt)]
  rw [escalar,hc]
  simp only [hq,marcaPeso,hm,Option.isSome_none,Bool.false_eq_true,if_false,one_mul,
    Nat.factorial_zero,Nat.cast_one]
  change _ = _ / (D.m.factorial:ℝ)
  ring

theorem porListas (g : ℕ) : ReinasC2Articulo.Fondo.vacio g =
    ∑ m ∈ range (2*g+1), (∑ x ∈ listas m (2*g), precio x *
      ∑ D ∈ bloqueD g x, ReinasPuente.Fondo.coef D) / m.factorial := by
  rw [axiales,← sum_fiberwise_of_maps_to (g:=perfil)
    (t:=(range (2*g+1)).sigma (fun k => listas k (2*g)))
    (fun D hD => contenido hD) escalar,sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,Finset.sum_div]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hv,he⟩ := mem_filter.mp hD
  rw [valorPerfilD hv,he]


def zona (S : Finset (Fin m)) := univ.filter fun p => nodo x p ∈ S

theorem pertenece (S : Finset (Fin m)) (p : Fin (nP x)) :
    p ∈ zona x S ↔ nodo x p ∈ S := by simp [zona]

theorem zonaTotal : zona x univ = univ := by ext; simp [zona]
theorem zonaResta (T S : Finset (Fin m)) :
    zona x (T \ S) = zona x T \ zona x S := by ext; simp [zona]

theorem cuentaZona (S : Finset (Fin m)) :
    (zona x S).card = ReinasC2Conjunto.Marca.coste x S + 2*S.card := by
  have hh : (zona x S).card = ∑ i ∈ S, aridad (x i) := by
    have hs : S = univ.filter (fun i => i ∈ S) := by ext i; simp
    rw [Finset.card_eq_sum_ones,zona,Finset.sum_filter,
      ← (enumera x).sum_comp (fun p => if nodo x p ∈ S then (1:ℕ) else 0), Fintype.sum_sigma]
    conv_rhs => rw [hs,Finset.sum_filter]
    simp [nodo,mul_ite]
  have he (i : Nudo) : aridad i = exceso i + 2 := rfl
  simp only [hh,he,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,ReinasC2Conjunto.Marca.coste]
  ring

theorem leeZona (S : Finset (Fin m)) :
    Wick.lista (pendienteP x) (zona x S) = trozo x S := by
  have hs : (univ : Finset (Fin m)).filter (fun i => i ∈ S) = S := by ext i; simp
  rw [zona,Wick.lista,Finset.prod_filter,
      ← (enumera x).prod_comp (fun p => if nodo x p ∈ S then Wick.forma (pendienteP x p) else 1),
      Fintype.prod_sigma]
  have he : (∏ i : Fin m, if i ∈ S then pol (x i) else 1) = trozo x S := by
    rw [← Finset.prod_filter,hs,trozo]
  rw [← he]
  simp [nodo,pendienteP,pol,ite_pow]

def conexaP (a : Fin (nP x)) (S : Finset (Fin m)) :=
  ∑ τ ∈ Wick.conexos (B x) a (zona x S), Wick.valor (F x) (zona x S) τ

def cortes (a : Fin (nP x)) (T : Finset (Fin m)) :=
  T.powerset.filter fun S => nodo x a ∈ S

theorem entra (a : Fin (nP x)) (T S : Finset (Fin m)) :
    S ∈ cortes x a T ↔ S ⊆ T ∧ nodo x a ∈ S := by simp [cortes]

theorem desglosa (a : Fin (nP x)) (T : Finset (Fin m)) (ha : nodo x a ∈ T) :
    wick (trozo x T) = ∑ S ∈ cortes x a T, conexaP x a S * wick (trozo x (T \ S)) := by
  have hi (Q : Finset (Fin m)) : Wick.entero (B x) (zona x Q) := by
    intro p hp q h
    exact (pertenece x Q q).mpr ((show nodo x p = nodo x q from h) ▸ ((pertenece x Q p).mp hp))
  rw [← leeZona,Wick.abiertaConexa _ (hi T) ((pertenece x T a).mpr ha)]
  symm
  refine sum_bij (fun S _ => zona x S) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hst,h⟩ := (entra x a T S).mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
      (pertenece x T p).mpr (hst ((pertenece x S p).mp hp))),(pertenece x S a).mpr h,hi S⟩
  · intro S _ P _ he
    ext i
    obtain ⟨p,rfl⟩ := sobre x i
    change zona x S = zona x P at he
    rw [← pertenece x S p,← pertenece x P p,he]
  · intro v hv
    obtain ⟨hsub,hv,hc⟩ := mem_filter.mp hv
    refine ⟨v.image (nodo x),(entra x a T _).mpr ⟨?_,mem_image_of_mem _ hv⟩,?_⟩
    · intro i hi'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
      exact (pertenece x T p).mp (mem_powerset.mp hsub hp)
    ext p
    rw [pertenece]
    constructor
    · intro h
      obtain ⟨q,hq,he⟩ := mem_image.mp h
      exact hc q hq p he
    · exact fun h => mem_image_of_mem _ h
  intro S _
  rw [← leeZona x (T \ S),zonaResta]
  rfl

set_option maxHeartbeats 350000
set_option maxRecDepth 550
local notation "pesoC" => ReinasC2Conjunto.Marca.coste

theorem positivo {S : Finset (Fin m)} (h : S.Nonempty) : 0 < pesoC x S := by
  exact Finset.sum_pos (fun i _ => Nat.succ_pos _) h

theorem parW (S : Finset (Fin m)) (h : wick (trozo x S) ≠ 0) :
    ∃ l : ℕ, pesoC x S = 2*l := by
  rw [← leeZona,Wick.sinCorte] at h
  obtain ⟨σ,hσ⟩ := nonempty_of_sum_ne_zero h
  obtain ⟨p,hp⟩ := Wick.paridad _ _ hσ
  rw [cuentaZona] at hp
  exact ⟨p-S.card,by omega⟩

theorem parte {S T : Finset (Fin m)} {a : Fin (nP x)}
    (hs : S ∈ cortes x a T) (hne : S ≠ T)
    (h : conexaP x a S * wick (trozo x (T \ S)) ≠ 0) :
    2 ≤ pesoC x S ∧ pesoC x S + 2 ≤ pesoC x T := by
  obtain ⟨h₁,h₂⟩ := (entra x a T S).mp hs
  have h3 : (T \ S).Nonempty := sdiff_nonempty.mpr (fun ht => hne (Subset.antisymm h₁ ht))
  have p := positivo x (show S.Nonempty from ⟨_,h₂⟩)
  have q := positivo x h3
  obtain ⟨σ,hσ⟩ := nonempty_of_sum_ne_zero
    (show conexaP x a S ≠ 0 from left_ne_zero_of_mul h)
  obtain ⟨i,hi⟩ := Wick.paridad _ _ (mem_filter.mp hσ).1
  rw [cuentaZona] at hi
  obtain ⟨j,hj⟩ := parW x _ (right_ne_zero_of_mul h)
  have hs' : pesoC x (T \ S) + pesoC x S = pesoC x T := sum_sdiff h₁
  omega

theorem basica (a : Fin (nP x)) (T : Finset (Fin m)) (ha : nodo x a ∈ T)
    (ht : pesoC x T = 2) : wick (trozo x T) = conexaP x a T := by
  rw [desglosa x a T ha, sum_eq_single_of_mem T ((entra x a T T).mpr ⟨Subset.rfl,ha⟩)]
  · simp [trozo,wick_uno]
  intro S hs ne
  by_contra h
  have := parte x hs ne h
  omega

def piezaC (S : Finset (Fin m)) : ℝ :=
  if pesoC x S = 2 then wick (trozo x S) * wick (trozo x (univ \ S)) else 0

theorem resta (a : Fin (nP x)) (hg : grado x = 4) :
    wick (ejes x) = conexaP x a univ + ∑ S ∈ cortes x a univ, piezaC x S := by
  have ht : pesoC x univ = 4 := hg
  have hh := desglosa x a univ (mem_univ _)
  have hu : univ ∈ cortes x a univ := (entra _ _ _ _).mpr ⟨Subset.rfl,mem_univ _⟩
  change wick (trozo x univ) = _
  rw [hh,← add_sum_erase _ _ hu]
  have hn : piezaC x univ = 0 := by simp [piezaC,ht]
  have he : ∑ S ∈ cortes x a univ, piezaC x S =
      ∑ S ∈ (cortes x a univ).erase univ, piezaC x S := by
    rw [← add_sum_erase _ _ hu,hn,zero_add]
  rw [he,sdiff_self,show trozo x ⊥ = 1 by change trozo x ∅ = 1; simp [trozo],wick_uno,mul_one]
  refine congrArg (_ + ·) (sum_congr rfl fun S hs => ?_)
  obtain ⟨hne,hs⟩ := mem_erase.mp hs
  unfold piezaC
  split
  next h => rw [basica x a S ((entra x a _ _).mp hs).2 h]
  next h =>
    by_contra hv
    have := parte x hs hne hv
    omega

theorem mitad (a : Fin (nP x)) (hg : grado x = 4) :
    (∑ S ∈ (univ : Finset (Fin m)).powerset, piezaC x S) =
      2 * ∑ S ∈ cortes x a univ, piezaC x S := by
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset (Fin m) => nodo x a ∈ S),two_mul]
  unfold cortes
  congr 1
  refine sum_bij' (fun S _ => univ \ S) (fun S _ => univ \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp [((mem_filter.mp hS).2)]
  · intro S hS
    simp [((mem_filter.mp hS).2)]
  · intro S _
    ext i
    simp
  · intro S _
    ext i
    simp
  intro S _
  have eq : univ \ (univ \ S) = S := by ext; simp
  have h := total x S
  have e : pesoC x (univ \ S) = 2 ↔ pesoC x S = 2 := by omega
  simp only [piezaC,e,eq]
  rw [mul_comm]

theorem existeP {g : ℕ} (hx : x ∈ listas m (2*g)) (hg : 0 < g) : Nonempty (Fin (nP x)) := by
  have he := numero x
  rw [enLista.mp hx] at he
  exact ⟨⟨0,by omega⟩⟩

theorem unoLocal (hx : x ∈ listas m 2) :
    (∑ D ∈ bloqueD 1 x, ReinasPuente.Fondo.coef D) = wick (ejes x) := by
  obtain ⟨a⟩ := existeP x (g:=1) hx (by decide)
  have h := basica x a univ (mem_univ _) (enLista.mp hx)
  rw [← sumaPareos (g:=1) x hx a]
  simp only [conexaP,zonaTotal,trozo] at h
  exact h.symm

theorem dosLocal (hx : x ∈ listas m 4) :
    (∑ D ∈ bloqueD 2 x, ReinasPuente.Fondo.coef D) =
      wick (ejes x) - (∑ S ∈ (univ : Finset (Fin m)).powerset, piezaC x S)/2 := by
  obtain ⟨a⟩ := existeP x (g:=2) hx (by decide)
  rw [← sumaPareos (g:=2) x hx a,resta x a (enLista.mp hx),mitad x a (enLista.mp hx)]
  simp only [conexaP,zonaTotal]
  ring

theorem parteMedia (S : Finset (Fin m)) :
    (∑ x ∈ listas m 4, precio x * piezaC x S) =
      pesoTotal bruto S.card 2 * pesoTotal bruto (univ \ S).card 2 := by
  unfold pesoTotal bruto
  rw [← distribuye 2 2 S (fun z => wick (ejes z)),sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have h : ejes (sublista S y) = trozo y S := prodSub pol _ _
  simp only [piezaC,h,resto,trozo,mul_ite,mul_zero,mul_assoc]

theorem parteBloque (m : ℕ) :
    (∑ x ∈ listas m 4, precio x *
      (∑ S ∈ (univ : Finset (Fin m)).powerset, piezaC x S)) / m.factorial =
    ∑ k ∈ range (m+1), bloque bruto k 2 * bloque bruto (m-k) 2 := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [parteMedia]
  rw [Wick.factorial]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := by have := mem_range.mp hk; omega
  have hc : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  have aux (S : Finset (Fin m)) (hS : S ∈ powersetCard k univ) :
      pesoTotal bruto S.card 2 * pesoTotal bruto (univ \ S).card 2 =
      pesoTotal bruto k 2 * pesoTotal bruto (m-k) 2 := by
    rw [Finset.card_sdiff (subset_univ S),card_univ,Fintype.card_fin,(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl aux,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]
  unfold bloque
  rw [div_mul_div_comm]

theorem vacioUno : ReinasC2Articulo.Fondo.vacio 1 = suma bruto 2 := by
  rw [porListas,suma]
  refine sum_congr rfl fun i _ => ?_
  unfold bloque pesoTotal bruto
  exact congrArg (· / (i.factorial:ℝ)) (sum_congr rfl fun y hy =>
    congrArg (precio y * ·) (unoLocal y hy))

theorem vacioDos : ReinasC2Articulo.Fondo.vacio 2 = suma bruto 4 - (suma bruto 2)^2/2 := by
  rw [porListas,pow_two,← triangulo bruto bruto 2 2]
  unfold suma
  rw [Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← parteBloque]
  unfold bloque pesoTotal bruto
  simp only [Finset.sum_div]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [dosLocal y hy]
  ring

end
end ReinasC2Filas.Vacio
