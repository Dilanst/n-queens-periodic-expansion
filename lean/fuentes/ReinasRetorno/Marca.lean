import ReinasTerna.Puerto
import ReinasTerna.Vuelta

/-! B5. La marca axial al grado (2,1). Se conserva la familia explícita
del puerto de marca y se contraen sus líneas antes de reunir diagramas. -/
namespace ReinasRetorno.Marca
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos ReinasFibras.Insercion
open ReinasMetas.Exterior ReinasRefina ReinasRamas
open ReinasMascara (cuatro)
open ReinasTerna.Puerto (primero apto entrada campoFisico sitioFisico)
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 4500000
set_option maxRecDepth 2600

variable {D : Diagrama} {T : Tablero} {X : Campos T}
variable {n s J p : ℕ} {L R C U : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def indices (D : Diagrama) (u : Fin T.n × Fin T.n) (k : Fin D.m) : ℤ :=
  idx (D.fam k) u.1 u.2

def lineas (T : Tablero) (D : Diagrama) :=
  Fintype.piFinset fun k : Fin D.m => T.lineas (D.fam k)

theorem ceroIdentidad (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (f : Linea → Linea → ℂ) (v : Puerto)
    (ht : D.tipo v = .identidad)
    (h : D.lineaP T pos lam mu v ≠ D.lineaP T pos lam mu (D.par v)) :
    entrada T D pos lam mu v f = 0 := by
  cases ha : v.esNudo <;> cases hb : (D.par v).esNudo <;>
    simp [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,ht,ha,hb,delta,h]

/-- Toda elección de líneas de nudo distinta de la de la casilla
común contiene una identidad nula, en cualquiera de las orientaciones. -/
theorem fija (hv : D.Valido) (hf : D.f = 0) (u : Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (hl : lam ≠ indices (T:=T) D u)
    (mu : ℤ) (f : Puerto → Linea → Linea → ℂ) :
    (∏ a ∈ D.primeros, entrada T D (fun _ => u) lam mu a (f a)) = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hl
  have he : ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧
      D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo k t := by
    by_contra hn
    have hf' : 0 < D.f := card_pos.mpr ⟨k.val,mem_filter.mpr ⟨mem_range.mpr k.isLt,hn⟩⟩
    omega
  obtain ⟨i,F,t,hi,hF,ht,hp⟩ := he
  have h := (sitio_mem D i F).mpr ⟨hi,hF⟩
  obtain ⟨ha,hinv,hne,hc⟩ := v_par hv h
  have hn : D.lineaP T (fun _ => u) lam mu (.sitio i F) ≠
      D.lineaP T (fun _ => u) lam mu (D.par (.sitio i F)) := by
    rw [hp,Diagrama.lineaP,dif_pos hi,Diagrama.lineaP,dif_pos k.isLt]
    intro h'
    apply hk
    rw [indices,← show F = D.fam k from (congrArg Prod.fst h')]
    exact (congrArg Prod.snd h').symm
  by_cases ho : (Puerto.sitio i F).orden < (D.par (.sitio i F)).orden
  · exact prod_eq_zero (mem_filter.mpr ⟨h,ho⟩) (ceroIdentidad _ _ _ _ _ ht hn)
  have ho' : (D.par (.sitio i F)).orden < (D.par (D.par (.sitio i F))).orden := by
    rw [hinv]
    have hh : (Puerto.sitio i F).orden ≠ (D.par (.sitio i F)).orden :=
      fun e => hne (orden_inj e).symm
    omega
  exact prod_eq_zero (mem_filter.mpr ⟨ha,ho'⟩)
    (ceroIdentidad _ _ _ _ _ (hc.trans ht) (by rw [hinv]; exact hn.symm))

def sitio (Y : DatosRama n s J p b B K r U L R C w) (u : Fin n × Fin n) : ℂ :=
  if cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L
    then dx (viva L Y.x) 0 (cuatro u.1 u.2) else 0

def nucleo (Y : DatosRama n s J p b B K r U L R C w)
    (v a : Puerto) (x y : Linea) : ℂ :=
  if a = v then dTorres (soporte n R) (soporte n C) s x y
  else if x ∈ soporte n L ∧ y ∈ soporte n L then
    Cuadrado.H n (catalogo n U) L (viva L Y.x) x y else 0

theorem escalaPar (Y : DatosRama n s J p b B K r U L R C w)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (a : Puerto) (ha : a ∈ D.primeros) :
    entrada T D pos lam mu a (campoFisico Y (primero D) a) =
      (if a ∈ (enlaces D).erase (primero D) then ((2*r:ℝ):ℂ) else 1) *
        entrada T D pos lam mu a (nucleo Y (primero D) a) := by
  obtain ⟨hp,ho⟩ := mem_filter.mp ha
  cases ht : D.tipo a with
  | identidad =>
    simp [entrada,ReinasTerna.Puerto.orienta,enlaces,ht]
  | campo =>
    by_cases h : a = primero D
    · have he : campoFisico Y (primero D) a = nucleo Y (primero D) a := by
        funext x y
        simp [campoFisico,nucleo,h]
      rw [he]
      simp [h]
    have he : a ∈ (enlaces D).erase (primero D) :=
      mem_erase.mpr ⟨h,mem_filter.mpr ⟨hp,ht,ho⟩⟩
    rw [if_pos he]
    have hw (x y : Linea) : campoFisico Y (primero D) a x y =
        ((2*r:ℝ):ℂ) * nucleo Y (primero D) a x y := by
      simp [campoFisico,nucleo,h,mul_ite]
    cases ha : a.esNudo <;> cases hb : (D.par a).esNudo <;>
      simp only [entrada,ReinasTerna.Puerto.orienta,ht,ha,hb,hw] <;> ring

/-- El exponente dos procede de los sitios y los enlaces restantes.
La igualdad también vale a radio cero. -/
theorem radio (Y : DatosRama n s J p b B K r U L R C w)
    (hv : D.Valido) (hm : D.marca ≠ none) (hd : apto D)
    (u : Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    let T := (Balance.motor Y).T
    sitioFisico Y u ^ D.q * (∏ a ∈ D.primeros,
      entrada T D (fun _ => u) lam mu a (campoFisico Y (primero D) a)) =
    ((2*r:ℝ):ℂ)^2 * (sitio Y u ^ D.q * ∏ a ∈ D.primeros,
      entrada T D (fun _ => u) lam mu a (nucleo Y (primero D) a)) := by
  intro T
  let W := (enlaces D).erase (primero D)
  have hs : sitioFisico Y u = ((2*r:ℝ):ℂ) * sitio Y u := by
    simp [sitioFisico,sitio,mul_ite]
  have hw : D.primeros.filter (fun a => a ∈ W) = W := by
    ext a
    exact mem_filter.trans (and_iff_right_of_imp (fun h => by
      obtain ⟨hp,_,ho⟩ := mem_filter.mp (mem_of_mem_erase h)
      exact mem_filter.mpr ⟨hp,ho⟩))
  have he : (∏ a ∈ D.primeros, if a ∈ W then ((2*r:ℝ):ℂ) else 1) =
      ((2*r:ℝ):ℂ)^W.card := by rw [← prod_filter,hw,prod_const]
  have ht : W.card + D.q = 2 := ReinasTerna.Puerto.cantidad hv hm hd.2.1
  rw [hs,mul_pow,prod_congr rfl (fun a ha => escalaPar Y (T:=T) (fun _ => u) lam mu a ha),
    prod_mul_distrib,he,← ht,pow_add]
  ring

/-- Cuenta las etiquetas de una misma familia que caen en cada eje.
El orden de los ejes decide el caso de solapamiento. -/
def masaEje (M : Finset ℤ) (F : Fam) (A E : Finset Linea) (s : ℝ) (x : Linea) : ℂ :=
  (((M.filter (fun i => (F,i) ∈ A)).card : ℂ) * filaT A E s x +
    ((M.filter (fun i => (F,i) ∉ A ∧ (F,i) ∈ E)).card : ℂ) * filaT E A s x)

theorem sumaEje (M : Finset ℤ) (F : Fam) (A E : Finset Linea) (s : ℝ) (x : Linea) :
    (∑ i ∈ M, (dTorres A E s (F,i) x : ℂ)) = masaEje M F A E s x := by
  unfold masaEje
  rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,
    sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : (F,i) ∈ A <;> by_cases he : (F,i) ∈ E <;> simp [dTorres,ha,he]

theorem sumaDelta (M : Finset ℤ) (F : Fam) (x : Linea) :
    (∑ i ∈ M, (delta (F,i) x : ℂ)) = if F = x.1 ∧ x.2 ∈ M then 1 else 0 := by
  rcases x with ⟨G,a⟩
  by_cases hg : F = G <;> simp [delta,hg,apply_ite Complex.ofReal]

theorem marcada (hm : D.marca ≠ none) : Puerto.marca ∈ D.Puertos := by
  rw [marca_mem]
  cases h : D.marca <;> simp_all

theorem primeroMem (hv : D.Valido) (hm : D.marca ≠ none) :
    primero D ∈ D.primeros := by
  obtain ⟨hp,hi,hn,_⟩ := v_par hv (marcada hm)
  unfold primero
  split
  · exact mem_filter.mpr ⟨marcada hm,by assumption⟩
  · rename_i ho
    have hh : Puerto.marca.orden ≠ (D.par .marca).orden :=
      fun h => hn (orden_inj h).symm
    exact mem_filter.mpr ⟨hp,by rw [hi]; omega⟩

theorem ajeno (hv : D.Valido) {v : Puerto} (h : v ∈ D.primeros.erase (primero D)) :
    v ≠ .marca ∧ D.par v ≠ .marca := by
  obtain ⟨hn,hp⟩ := mem_erase.mp h
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  have hi := (v_par hv hp).2.1
  constructor
  · rintro rfl
    exact hn (by rw [primero,if_pos ho])
  intro hm
  rw [hm] at hi ho
  exact hn (by rw [primero,hi,if_neg (not_lt.mpr ho.le)])

theorem independiente (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ)
    (mu : ℤ) {v : Puerto} (h : v ≠ .marca) :
    D.lineaP T pos lam mu v = D.lineaP T pos lam 0 v := by
  cases v <;> first | rfl | contradiction

def signo (D : Diagrama) : ℂ := if (D.par .marca).esNudo then 1 else -1

def cabeza (T : Tablero) (D : Diagrama) (A E : Finset Linea) (s : ℝ) (x : Linea) : ℂ :=
  let F := D.marca.getD .R
  let M := D.lineasMarca T
  signo D * (if D.tipo .marca = .identidad then
    (if F = x.1 ∧ x.2 ∈ M then 1 else 0)
    else -masaEje M F A E s x)

theorem extremo (hv : D.Valido) (hm : D.marca ≠ none)
    {A E : Finset Linea} (hd : Disjoint A E) (a : ℝ)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    let x := D.lineaP T pos lam 0 (D.par .marca)
    let y := (D.marca.getD .R, mu)
    entrada T D pos lam mu (primero D) (fun i j => dTorres A E a i j) =
      signo D * (if D.tipo .marca = .identidad then (delta y x : ℂ)
        else -(dTorres A E a y x : ℂ)) := by
  intro x y
  obtain ⟨_,hi,hn,ht⟩ := v_par hv (marcada hm)
  have hx : D.lineaP T pos lam mu (D.par .marca) = x := independiente pos lam mu hn
  have hy : D.lineaP T pos lam mu .marca = y := rfl
  have he : delta x y = delta y x := by simp [delta,eq_comm]
  have hf := simetriaTorres hd a x y
  have hz : Puerto.marca.esNudo = false := rfl
  unfold primero
  split <;> cases h : D.tipo .marca <;> cases hu : (D.par .marca).esNudo <;>
    simp only [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,hi,ht,h,hu,hz,
      hx,hy,he,hf,signo,if_true,if_false,reduceCtorEq,Complex.ofReal_neg,Bool.false_eq_true] <;>
    ring

theorem sumaExtremo (hv : D.Valido) (hm : D.marca ≠ none)
    {A E : Finset Linea} (hd : Disjoint A E) (a : ℝ)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) :
    (∑ mu ∈ D.lineasMarca T,
      entrada T D pos lam mu (primero D) (fun i j => dTorres A E a i j)) =
      cabeza T D A E a (D.lineaP T pos lam 0 (D.par .marca)) := by
  rw [sum_congr rfl (fun mu _ => extremo hv hm hd a pos lam mu),← mul_sum]
  by_cases h : D.tipo .marca = .identidad <;>
    simp only [cabeza,h,if_true,if_false,sumaDelta,sum_neg_distrib,sumaEje]

def resto (T : Tablero) (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (f : Puerto → Linea → Linea → ℂ) :=
  ∏ v ∈ D.primeros.erase (primero D), entrada T D pos lam 0 v (f v)

theorem sumaMarca (hv : D.Valido) (hm : D.marca ≠ none)
    {A E : Finset Linea} (hd : Disjoint A E) (a : ℝ)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ)
    (f : Puerto → Linea → Linea → ℂ)
    (hf : f (primero D) = fun x y => (dTorres A E a x y : ℂ)) :
    (∑ mu ∈ D.lineasMarca T, ∏ v ∈ D.primeros, entrada T D pos lam mu v (f v)) =
      cabeza T D A E a (D.lineaP T pos lam 0 (D.par .marca)) * resto T D pos lam f := by
  rw [← sumaExtremo hv hm hd a (T:=T) pos lam,sum_mul]
  refine sum_congr rfl fun mu _ => ?_
  rw [← mul_prod_erase _ _ (primeroMem hv hm),hf]
  congr 1
  refine prod_congr rfl fun v h => ?_
  obtain ⟨h₁,h₂⟩ := ajeno hv h
  simp only [entrada,Diagrama.entrada,independiente pos lam mu h₁,independiente pos lam mu h₂]

def comun (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (u : Fin n × Fin n) : ℂ :=
  let T := (Balance.motor Y).T
  let lam := indices (T:=T) D u
  if lam ∈ lineas T D then
    Paralelas.factor T D * (sitio Y u ^ D.q *
      (cabeza T D (soporte n R) (soporte n C) s
        (D.lineaP T (fun _ => u) lam 0 (D.par .marca)) *
        resto T D (fun _ => u) lam (nucleo Y (primero D))))
  else 0

/-- No quedan sumas de líneas en la contribución ordinaria. La fórmula
conserva la restricción a líneas vivas incluso en casillas de masa cero. -/
theorem porDiagrama (Y : DatosRama n s J p b B K r U L R C w)
    (hv : D.Valido) (hm : D.marca ≠ none) (hd : apto D) :
    ReinasTerna.Puerto.peso Y D = ((2*r:ℝ):ℂ)^2 * ∑ u, comun Y D u := by
  let T := (Balance.motor Y).T
  let f := nucleo Y (primero D)
  have hf : f (primero D) = fun x y => (dTorres (soporte n R) (soporte n C) s x y : ℂ) := by
    funext x y
    simp [f,nucleo]
  change (∑ u : Fin n × Fin n, ∑ lam ∈ lineas T D, ∑ mu ∈ D.lineasMarca T,
    Paralelas.factor T D * (sitioFisico Y u ^ D.q * ∏ a ∈ D.primeros,
      entrada T D (fun _ => u) lam mu a (campoFisico Y (primero D) a))) = _
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  let l := indices (T:=T) D u
  have hn (lam : Fin D.m → ℤ) (hne : lam ≠ l) :
      (∑ mu ∈ D.lineasMarca T, Paralelas.factor T D * (sitioFisico Y u ^ D.q *
        ∏ a ∈ D.primeros, entrada T D (fun _ => u) lam mu a (campoFisico Y (primero D) a))) = 0 := by
    refine sum_eq_zero fun mu _ => ?_
    rw [fija hv hd.1 (T:=T) u lam hne mu (campoFisico Y (primero D)),mul_zero,mul_zero]
  by_cases hl : l ∈ lineas T D
  · rw [sum_eq_single_of_mem l hl (fun lam _ hne => hn lam hne)]
    change (∑ mu ∈ D.lineasMarca T, Paralelas.factor T D * (sitioFisico Y u ^ D.q *
      ∏ a ∈ D.primeros, entrada T D (fun _ => u) l mu a (campoFisico Y (primero D) a))) = _
    rw [← mul_sum,sum_congr rfl (fun mu _ => radio Y hv hm hd u l mu),← mul_sum,← mul_sum]
    rw [sumaMarca hv hm (separadas n Y.H.separa) s (T:=T) (fun _ => u) l f hf]
    dsimp only [comun]
    rw [if_pos hl]
    ring
  · dsimp only [comun]
    rw [if_neg hl,mul_zero]
    exact sum_eq_zero fun lam h => hn lam (fun e => hl (e ▸ h))

def ordinarios (Y : DatosRama n s J p b B K r U L R C w) :=
  ∑ d ∈ ReinasTerna.Puerto.ordinarios (Balance.motor Y).T with apto d, ∑ u, comun Y d u

theorem conSitios (Y : DatosRama n s J p b B K r U L R C w) :
    ReinasTerna.Puerto.suma Y = ((2*r:ℝ):ℂ)^2 * ordinarios Y := by
  unfold ReinasTerna.Puerto.suma ordinarios
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,ha⟩ := mem_filter.mp hd
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 (Balance.motor Y).T).2.choose_spec.1 d).mp
    (mem_filter.mp (mem_filter.mp hd).1).1
  exact porDiagrama Y hv hm ha

section SinSitio


structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  marca : D.marca ≠ none
  cero : D.q = 0
  uno : D.m = 1
  coste : D.coste = 1

variable {v : Puerto}

theorem deNudo (h : Forma D) {a : Puerto} (ha : a ∈ D.Puertos) (hn : a ≠ .marca) :
    ∃ t, a = .nudo 0 t := by
  cases a with
  | marca => contradiction
  | sitio i F =>
    have := ((sitio_mem D i F).mp ha).1
    have := h.cero
    omega
  | nudo k t =>
    have := ((nudo_mem D k t).mp ha).1
    have := h.uno
    exact ⟨t,by rw [show k = 0 by omega]⟩

theorem unRetorno (h : Forma D) :
    ∃ v, D.primeros.erase (primero D) = {v} ∧ v ∈ enlaces D := by
  have hj := h.coste
  have hq := h.cero
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = 1 := by simp [Diagrama.f,hq,h.uno]
  unfold Diagrama.coste at hj
  have h1 : (enlaces D).erase (primero D) = D.primeros.erase (primero D) := by
    ext a
    constructor
    · intro ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      obtain ⟨hp,_,ho⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hp,ho⟩⟩
    intro ha
    obtain ⟨hn,hp⟩ := ajeno h.valida ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    obtain ⟨ha,ho⟩ := mem_filter.mp ha
    refine mem_erase.mpr ⟨hne,mem_filter.mpr ⟨ha,?_,ho⟩⟩
    cases ht : D.tipo a with
    | campo => rfl
    | identidad =>
      obtain ⟨t,hh⟩ := deNudo h ha hn
      obtain ⟨u,hh'⟩ := deNudo h (v_par h.valida ha).1 hp
      exact ((v_ident h.valida ha ht).2 ⟨by simp [hh,Puerto.esNudo],by simp [hh',Puerto.esNudo]⟩).elim
  have hc : ((enlaces D).erase (primero D)).card = 1 := by
    have hk : (enlaces D).card = D.k := rfl
    have he := (ReinasTerna.Puerto.orientacion h.valida h.marca).1
    have hm := (marca_mem D).mp (marcada h.marca)
    cases ht : D.tipo .marca with
    | campo =>
      rw [card_erase_of_mem (he.mpr ht)]
      have : D.xb = 0 := by simp [Diagrama.xb,ht]
      omega
    | identidad =>
      have hn : primero D ∉ enlaces D := fun hh => by
        have := he.mp hh
        rw [ht] at this
        contradiction
      rw [erase_eq_of_not_mem hn]
      have : D.xb = 1 := by simp [Diagrama.xb,ht,hm]
      omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  exact ⟨v,h1.symm.trans hv,mem_of_mem_erase (by rw [hv]; simp : v ∈ (enlaces D).erase (primero D))⟩

structure Lazo (D : Diagrama) (v : Puerto) : Prop extends Forma D where
  unico : D.primeros.erase (primero D) = {v}
  enlace : v ∈ enlaces D

theorem nudos (h : Lazo D v) :
    (∃ t, v = .nudo 0 t) ∧ (∃ t, D.par v = .nudo 0 t) ∧ v ≠ primero D := by
  have hmem : v ∈ D.primeros.erase (primero D) := by rw [h.unico]; simp
  obtain ⟨h₁,h₂⟩ := ajeno h.valida hmem
  have hp := (mem_filter.mp h.enlace).1
  exact ⟨deNudo h.toForma hp h₁,deNudo h.toForma (v_par h.valida hp).1 h₂,(mem_erase.mp hmem).1⟩

theorem perfil (h : Lazo D v) (A : Ficha D) :
    ((gradoSitios A,gradoAuxiliar A) = (2,1) ∧ sinExceso A ∧ Catalogo.soporte A) ↔
      ReinasTerna.Vuelta.perfil v A := by
  have hq := h.cero
  have hv := h.enlace
  obtain ⟨⟨t,hv'⟩,⟨u,hu⟩,hn⟩ := nudos h
  constructor
  · rintro ⟨_,hs,⟨_,hr|hp⟩|⟨hq',_⟩⟩
    · obtain ⟨a,ha,hl,ht,hz,k,t',u',ha',he⟩ := hr
      have hne : a ≠ primero D := by
        intro e
        have hh := (ReinasTerna.Puerto.orientacion h.valida h.marca).2
        rw [← e,he,ha'] at hh
        simp at hh
      obtain ⟨hp,_,ho⟩ := mem_filter.mp ha
      have hm : a ∈ D.primeros.erase (primero D) :=
        mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hp,ho⟩⟩
      rw [h.unico,mem_singleton] at hm
      rw [hm] at hl ht hz
      intro p hp
      unfold ReinasTerna.Vuelta.pasa
      split
      · rename_i e
        rw [e]
        exact ⟨hl,(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs.2.2 v hv,ht⟩
      · exact hz p hp (by assumption)
    · exact (h.marca hp.1).elim
    · omega
  intro ha
  obtain ⟨hl,hs,ht⟩ := ReinasTerna.Vuelta.principal A hv ha
  have hz (p) (hp : p ∈ enlaces D) (hne : p ≠ v) :=
    ReinasTerna.Vuelta.otros A ha hp hne
  have hs' (p) (hp : p ∈ enlaces D) : (A.cadena p).sitios.sum = 0 := by
    by_cases e : p = v
    · exact e.symm ▸ hs
    rw [List.length_eq_zero_iff.mp (hz p hp e),List.sum_nil]
  have ho : (∑ i, A.orden i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have := i.isLt
    omega
  have hc : (∑ p ∈ enlaces D, longitud (A.cadena p)) = 2 := by
    rw [sum_eq_single_of_mem v hv hz,hl]
  have hg : gradoSitios A = 2 := by
    simp only [gradoSitios,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      ho,hq,hc,sum_eq_zero hs',zero_mul,zero_add,add_zero]
  refine ⟨Prod.ext hg ?_,⟨by rw [reales,hq,zero_add]; exact hc,ho,sum_eq_zero hs'⟩,
    .inl ⟨hq,.inl ⟨v,hv,hl,ht,hz,0,t,u,hv',hu⟩⟩⟩
  change gradoAuxiliar A = 1
  have hlib : (ReinasCorrespondencia.libres A).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_not_mem
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have h' := h.uno
    have := mem_range.mp hk
    rw [show k = 0 by omega] at hk'
    obtain ⟨hp,htt,hor⟩ := mem_filter.mp hv
    have hp' : Puerto.nudo 0 t ∈ D.Puertos := hv' ▸ hp
    have hh := hk' t ((nudo_mem D 0 t).mp hp').2
    rw [← hv'] at hh
    simp [enCampo,htt,hor,ht] at hh
  have hm := marcada h.marca
  have he (p) (hp : p ∈ (enlaces D).erase v) : (tramos (A.cadena p)).card = 1 := by
    simp [tramos,hz p (mem_of_mem_erase hp) (mem_erase.mp hp).1]
  have hh : paresElementales A = D.k - 1 := by
    rw [paresElementales,← add_sum_erase _ _ hv,ht,card_empty,sum_congr rfl he,
      sum_const,smul_eq_mul,mul_one,card_erase_of_mem hv,zero_add]
    rfl
  have hj := h.coste
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = 1 := by simp [Diagrama.f,hq,h.uno]
  unfold Diagrama.coste at hj
  have hb : (marcaIdentidad A).card = D.xb := by
    have hi := (marca_mem D).mp hm
    cases h' : D.tipo .marca with
    | identidad => simp [Diagrama.xb,hi,h',marcaIdentidad,hm,extremos,enCampo]
    | campo =>
      have hlen := hz _ ((ReinasTerna.Puerto.orientacion h.valida h.marca).1.mpr h') hn.symm
      have hmem : Puerto.marca ∈ extremos A := by
        refine mem_filter.mpr ⟨hm,h',?_⟩
        unfold primero at hlen
        split at hlen
        · rename_i h₁
          simp [h₁,tramos,hlen]
        · rename_i h₁
          simp [h₁,tramos,hlen]
      simp [Diagrama.xb,h',marcaIdentidad,hmem]
  have hb' : D.xb ≤ 1 := by unfold Diagrama.xb; split <;> omega
  rw [gradoAuxiliar,hlib,hh,hb]
  omega

def lee (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (a : Puerto) :=
  ∑ i ∈ (parAbierto X D pos lam mu a).claves with
    D.tipo a = .campo → ReinasTerna.Vuelta.pasa v a (leePuerto E D pos lam mu a i),
    (parAbierto X D pos lam mu a).peso i

theorem extrae (E : Etiquetas X) (D : Diagrama) (v : Puerto)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      ReinasTerna.Vuelta.perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ D.primeros, lee E D v pos lam mu p := by
  rw [← prod_attach D.primeros (lee E D v pos lam mu),← univ_eq_attach]
  unfold lee
  rw [prod_univ_sum (fun p : D.primeros => (parAbierto X D pos lam mu p).claves.filter
    (fun i => D.tipo p = .campo → ReinasTerna.Vuelta.pasa v p (leePuerto E D pos lam mu p i)))
    (fun p i => (parAbierto X D pos lam mu p).peso i)]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [prodPaq,mem_filter,Fintype.mem_piFinset]
  have hh (p) (hp : p ∈ D.primeros) :
      (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
        leePuerto E D pos lam mu p (a ⟨p,hp⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp]
  constructor
  · rintro ⟨hm,h⟩ p
    refine ⟨hm p,?_⟩
    intro ht
    rw [← hh p p.property]
    obtain ⟨hp,ho⟩ := mem_filter.mp p.property
    exact h p (mem_filter.mpr ⟨hp,ht,ho⟩)
  · intro h
    refine ⟨fun p => (h p).1,?_⟩
    intro p hp
    obtain ⟨hp,ht,ho⟩ := mem_filter.mp hp
    have hm : p ∈ D.primeros := mem_filter.mpr ⟨hp,ho⟩
    rw [hh p hm]
    exact (h ⟨p,hm⟩).2 ht

def sector (E : Etiquetas X) (D : Diagrama) :=
  ∑ i ∈ (((redAbierta X D).claves.filter fun i =>
    grados (fichasRed E) D i = (2,1)).filter fun i =>
      sinExceso (fichasRed E D i)).filter (fun i => Catalogo.soporte (fichasRed E D i)),
    (redAbierta X D).peso i

theorem desarma (E : Etiquetas X) (h : Lazo D v) :
    sector E D =
      ∑ pos : Fin D.q → Fin T.n × Fin T.n, ∑ lam ∈ lineas T D, ∑ mu ∈ D.lineasMarca T,
        Paralelas.factor T D * ∏ p ∈ D.primeros, lee E D v pos lam mu p := by
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have hi := i.isLt; have := h.cero; omega⟩
  have he : sector E D = ReinasTerna.Vuelta.pieza E D v := by
    unfold sector ReinasTerna.Vuelta.pieza
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter,and_assoc]
    exact and_congr_right fun _ => perfil h _
  rw [he]
  unfold ReinasTerna.Vuelta.pieza
  rw [sum_filter]
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma,lineas]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => sum_congr rfl fun mu _ => ?_
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  let B := fun p : D.primeros => parAbierto X D pos lam mu p
  simp only [terminoAbierto,escalaPaq,cruzaPaq,sum_product]
  calc
    _ = ∑ b ∈ (prodPaq A).claves, Paralelas.factor T D * ((prodPaq A).peso b *
        (∑ a ∈ (prodPaq B).claves with ReinasTerna.Vuelta.perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
          (prodPaq B).peso a)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_filter,mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp [Paralelas.factor,mul_assoc,A,B]
    _ = _ := by
      have h' (b : (prodPaq A).indice) :
          (∑ a ∈ (prodPaq B).claves with ReinasTerna.Vuelta.perfil v (fichasRed E D ⟨pos,lam,mu,b,a⟩),
            (prodPaq B).peso a) = ∏ p ∈ D.primeros, lee E D v pos lam mu p :=
        extrae E D v pos lam mu b
      simp_rw [h']
      rw [← mul_sum,Abiertas.sinSitios]

theorem parMarca (Y : DatosRama n s J p b B K r U L R C w) (hN : 0 < ordenInsercion J n)
    (h : Lazo D v) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    lee (Balance.motor Y).etiquetas D v pos lam mu (primero D) =
      entrada (Balance.motor Y).T D pos lam mu (primero D)
        (fun x y => dTorres (soporte n R) (soporte n C) s x y) := by
  have he : lee (Balance.motor Y).etiquetas D v pos lam mu (primero D) =
      ReinasTerna.Puerto.parLeido (Balance.motor Y).etiquetas D pos lam mu (primero D) := by
    unfold lee ReinasTerna.Puerto.parLeido
    refine sum_congr (filter_congr ?_) fun _ _ => rfl
    intro i _
    simp [ReinasTerna.Vuelta.pasa,Abiertas.pasa,(nudos h).2.2.symm]
  have hf : campoFisico Y (primero D) (primero D) =
      fun x y => (dTorres (soporte n R) (soporte n C) s x y : ℂ) := by
    funext x y
    simp [campoFisico]
  rw [he,ReinasTerna.Puerto.evalua,ReinasTerna.Puerto.campoRama Y hN,hf]

def vuelta (Y : DatosRama n s J p b B K r U L R C w) (x : Linea) : ℂ :=
  let H := Cuadrado.H n (catalogo n U) L (viva L Y.x)
  ∑ j ∈ soporte n L, H x j * H j x

theorem parLazo (Y : DatosRama n s J p b B K r U L R C w) (hN : 2 ≤ ordenInsercion J n)
    (h : Lazo D v) (pos : Fin D.q → Fin n × Fin n) (l : ℤ)
    (hl : l ∈ (tablero n s L).lineas (D.fam 0)) (mu : ℤ) :
    lee (Balance.motor Y).etiquetas D v pos (fun _ => l) mu v =
      -((2*r:ℝ):ℂ)^2 * vuelta Y (D.fam 0,l) := by
  let M := Balance.motor Y
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  let x := D.lineaP M.T pos (fun _ => l) mu
  have hx : (D.fam 0,l) ∈ S := (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.fam 0,l)).mp hl
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩,_⟩ := nudos h
  have ht' := (mem_filter.mp h.enlace).2.1
  have he : lee M.etiquetas D v pos (fun _ => l) mu v =
      ReinasTerna.Vuelta.campoLeido M.etiquetas v v (x v) (x (D.par v)) := by
    unfold lee
    simp only [ht',true_implies]
    exact ReinasTerna.Vuelta.campoKK M.etiquetas v v (D.entrada M.T pos (fun _ => l) mu v)
      (x v) (x (D.par v)) (D.tipo v) v.esNudo (D.par v).esNudo ht'
      (by simp [ht,Puerto.esNudo]) (by simp [hu,Puerto.esNudo])
  have h₁ : x v = (D.fam 0,l) := by simp [x,ht,Diagrama.lineaP,h.uno]
  have h₂ : x (D.par v) = (D.fam 0,l) := by simp [x,hu,Diagrama.lineaP,h.uno]
  rw [he,h₁,h₂]
  refine (ReinasTerna.Vuelta.localiza S A E s (2*r) N I W v v _ _).trans ?_
  rw [if_pos rfl]
  exact Cadenas.vueltaPura S A E s (2*r) N I W hN hx

end SinSitio

section Contraccion

theorem sumaNudo (hm : D.m = 1) (g : (Fin D.m → ℤ) → ℂ) :
    (∑ lam ∈ lineas T D, g lam) = ∑ l ∈ T.lineas (D.fam 0), g (fun _ => l) := by
  let z : Fin D.m := ⟨0,by omega⟩
  have he (k : Fin D.m) : k.val = 0 := by have := k.isLt; omega
  symm
  refine sum_bij (fun l _ _ => l) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    exact Fintype.mem_piFinset.mpr fun k => by rw [he k]; exact hl
  · intro l _ l' _ h
    exact congrFun h z
  · intro lam hl
    refine ⟨lam z,(Fintype.mem_piFinset.mp hl z),funext fun k => ?_⟩
    exact congrArg lam (Fin.ext (he k).symm)

def cubico (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama) :=
  let T := (Balance.motor Y).T
  ∑ l ∈ T.lineas (D.fam 0), Paralelas.factor T D *
    (cabeza T D (soporte n R) (soporte n C) s (D.fam 0,l) * vuelta Y (D.fam 0,l))

/-- En el perfil sin sitios ordinarios queda la traza de dos factores H
sobre la línea del nudo. El signo global viene de la arista de longitud dos. -/
theorem sinOrdinarios (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 2 ≤ ordenInsercion J n) (h : Forma D) :
    sector (Balance.motor Y).etiquetas D = -((2*r:ℝ):ℂ)^2 * cubico Y D := by
  obtain ⟨v,hu,hv⟩ := unRetorno h
  have hl : Lazo D v := ⟨h,hu,hv⟩
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have hi := i.isLt; have := h.cero; omega⟩
  let T := (Balance.motor Y).T
  let M := Balance.motor Y
  rw [desarma _ hl,Fintype.sum_unique,sumaNudo (T:=M.T) h.uno]
  dsimp only [cubico]
  rw [mul_sum]
  refine sum_congr rfl fun l hline => ?_
  let pos : Fin D.q → Fin n × Fin n := default
  let lam := fun _ : Fin D.m => l
  let f := fun x y => (dTorres (soporte n R) (soporte n C) (s:ℝ) x y : ℂ)
  have hm (mu : ℤ) :
      (∏ a ∈ D.primeros, lee M.etiquetas D v pos lam mu a) =
        entrada T D pos lam mu (primero D) f * (-((2*r:ℝ):ℂ)^2 * vuelta Y (D.fam 0,l)) := by
    rw [← mul_prod_erase _ _ (primeroMem h.valida h.marca),hu,prod_singleton,
      parMarca Y (by omega) hl,parLazo Y hN hl pos l hline]
  obtain ⟨hp,_,hn,_⟩ := v_par h.valida (marcada h.marca)
  obtain ⟨t,ht⟩ := deNudo h hp hn
  have hh : D.lineaP T pos lam 0 (D.par .marca) = (D.fam 0,l) := by
    simp [ht,Diagrama.lineaP,h.uno,lam]
  change (∑ mu ∈ D.lineasMarca T, Paralelas.factor T D *
    ∏ a ∈ D.primeros, lee M.etiquetas D v pos lam mu a) = _
  rw [← mul_sum,sum_congr rfl (fun mu _ => hm mu),← sum_mul]
  unfold f
  rw [sumaExtremo h.valida h.marca (separadas n Y.H.separa),hh]
  dsimp only [T]
  ring

def sinSitio (Y : DatosRama n s J p b B K r U L R C w) :=
  ∑ d ∈ ReinasTerna.Puerto.sinSitio (Balance.motor Y).T, cubico Y d

theorem formaSinSitio (hd : D ∈ ReinasTerna.Puerto.sinSitio T) :
    Forma D ∧ D.puertos 0 = 3 := by
  obtain ⟨hd,hq⟩ := mem_filter.mp hd
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  obtain ⟨hv,_,hm,hj⟩ := ((sumasFinitas 1 T).2.choose_spec.1 D).mp hd
  rcases hl with ⟨_,hu,h₃⟩|⟨hq',_⟩|⟨hq',_⟩
  · exact ⟨⟨hv,hm,hq,hu,by simpa using hj⟩,h₃⟩
  · omega
  · omega

theorem sinSitios (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 2 ≤ ordenInsercion J n) :
    Catalogo.suma (Balance.motor Y).etiquetas (ReinasTerna.Puerto.sinSitio (Balance.motor Y).T) =
      -((2*r:ℝ):ℂ)^2 * sinSitio Y := by
  unfold Catalogo.suma sinSitio
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  exact sinOrdinarios Y hN (formaSinSitio hd).1

def marca (Y : DatosRama n s J p b B K r U L R C w) :=
  (s:ℂ) * ((2*r:ℝ):ℂ)^2 * (ordinarios Y - sinSitio Y)

/-- Reducción del segundo miembro marcado de contactosDos a una suma
sin etiquetas de marca y con una única línea de nudo en los retornos. -/
theorem fisica (Y : DatosRama n s J p b B K r U L R C w)
    (hN : 2 ≤ ordenInsercion J n) :
    let M := Balance.motor Y
    (s:ℂ) * (Catalogo.suma M.etiquetas (ReinasTerna.Puerto.sinSitio M.T) +
      ReinasTerna.Puerto.suma Y) = marca Y := by
  intro M
  rw [sinSitios Y hN,conSitios Y,marca]
  ring

end Contraccion

section Atomos

def masas (Y : DatosRama n s J p b B K r U L R C w) := dx (viva L Y.x) 0

/-- La línea común k se retira una sola vez. Al contraer el Gram, el
sumando retirado es el cuadrado de la derivada nula del margen en k. -/
theorem dosAtomos (Y : DatosRama n s J p b B K r U L R C w) {k : ℕ} (hk : k ∈ L) :
    let I := fibrasFila (catalogo n U) L
    vuelta Y (nombre n k) = ∑ a ∈ I, ∑ e ∈ I,
      if k ∈ a ∩ e then (((a ∩ e).card-1:ℕ):ℂ) * masas Y a * masas Y e else 0 := by
  intro I
  let W := catalogo n U
  let x := viva L Y.x
  let u := masas Y
  let y := fun a : Finset ℕ => if k ∈ a then u a else 0
  have hm : Pares.proyecta W L (dx x 0) k = 0 := Margenes.derivada Y hk
  have he : vuelta Y (nombre n k) = Pares.bilineal W L y y := by
    rw [Pares.contrae]
    dsimp only [vuelta,soporte]
    rw [sum_image (inyectivo n).injOn]
    refine sum_congr rfl fun j _ => ?_
    rw [Cuadrado.simetria n W L x (nombre n j),Cuadrado.entrada n k j hm] <;> rfl
  have hz : (∑ a ∈ I, y a) = 0 := hm
  have hz' : (∑ a ∈ I, ∑ e ∈ I, y a * y e) = 0 := by
    simp only [← mul_sum,hz,mul_zero,sum_const_zero]
  rw [he]
  conv_lhs => rw [← sub_zero (Pares.bilineal W L y y),← hz']
  change ((∑ a ∈ I, ∑ e ∈ I, ((a ∩ e).card:ℂ) * y a * y e) - _) = _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : k ∈ a ∩ e
  · have h₁ : 1 ≤ (a ∩ e).card := card_pos.mpr ⟨k,h⟩
    simp only [if_pos h,Nat.cast_sub h₁,Nat.cast_one,y,if_pos (mem_inter.mp h).1,
      if_pos (mem_inter.mp h).2,u]
    ring
  rw [if_neg h]
  by_cases ha : k ∈ a
  · have he' : k ∉ e := fun h' => h (mem_inter.mpr ⟨ha,h'⟩)
    simp [y,he']
  simp [y,ha]

theorem familia (n s : ℕ) (L : Finset ℕ) (F : Fam) (g : Linea → ℂ) :
    (∑ l ∈ (tablero n s L).lineas F, g (F,l)) =
      ∑ k ∈ L with (nombre n k).1 = F, g (nombre n k) := by
  rw [Extremos.lineasFinal]
  change (∑ l ∈ (L.filter (fun k => (nombre n k).1 = F)).image
    (fun k => (nombre n k).2), g (F,l)) = _
  rw [sum_image]
  · refine sum_congr rfl fun k hk => congrArg g (Prod.ext (mem_filter.mp hk).2.symm rfl)
  · intro i hi j hj h
    exact inyectivo n (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h)

def coeficiente (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama) (M : Finset ℕ) :=
  let T := (Balance.motor Y).T
  ∑ k ∈ M with (nombre n k).1 = D.fam 0, Paralelas.factor T D *
    cabeza T D (soporte n R) (soporte n C) s (nombre n k)

theorem cubicoEnPares (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama) :
    let I := fibrasFila (catalogo n U) L
    cubico Y D = ∑ a ∈ I, ∑ e ∈ I, coeficiente Y D (a ∩ e) *
      ((((a ∩ e).card-1:ℕ):ℂ) * masas Y a * masas Y e) := by
  intro I
  let T := (Balance.motor Y).T
  let g := fun x => cabeza T D (soporte n R) (soporte n C) s x
  let S := L.filter fun k => (nombre n k).1 = D.fam 0
  let z := fun a e : Finset ℕ => (((a ∩ e).card-1:ℕ):ℂ) * masas Y a * masas Y e
  refine (familia n s L (D.fam 0) (fun x => Paralelas.factor T D * (g x * vuelta Y x))).trans ?_
  have hu (k) (hk : k ∈ S) :
      Paralelas.factor T D * (g (nombre n k) * vuelta Y (nombre n k)) =
      ∑ a ∈ I, ∑ e ∈ I, if k ∈ a ∩ e then
        (Paralelas.factor T D * g (nombre n k)) * z a e else 0 := by
    rw [dosAtomos Y (mem_filter.mp hk).1]
    simp only [mul_sum,mul_ite,mul_zero,mul_assoc,I,z]
  rw [sum_congr rfl hu,sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have he : S.filter (fun k => k ∈ a ∩ e) = (a ∩ e).filter (fun k => (nombre n k).1 = D.fam 0) := by
    have h : a ⊆ L := (mem_filter.mp ha).2
    ext k
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨h p.1.1,p.2⟩,p.1⟩⟩
  rw [← sum_filter,he,← sum_mul]
  rfl

def total (Y : DatosRama n s J p b B K r U L R C w) (M : Finset ℕ) :=
  ∑ d ∈ ReinasTerna.Puerto.sinSitio (Balance.motor Y).T, coeficiente Y d M

def cruces (Y : DatosRama n s J p b B K r U L R C w) :=
  let I := fibrasFila (catalogo n U) L
  ∑ a ∈ I, ∑ e ∈ I, total Y (a ∩ e) *
    ((((a ∩ e).card-1:ℕ):ℂ) * masas Y a * masas Y e)

theorem porCruces (Y : DatosRama n s J p b B K r U L R C w) : sinSitio Y = cruces Y := by
  unfold sinSitio
  rw [sum_congr rfl (fun d _ => cubicoEnPares Y d),sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul]
  rfl

/-- Para comparar con pesoMarca se usa exactamente el mismo excedente
de la intersección que en la contracción del nudo cúbico. -/
theorem objetivo (Y : DatosRama n s J p b B K r U L R C w) :
    let W := catalogo n U
    let c := (((2*r)^2:ℝ):ℂ)/2
    marca Y = c * Cuadrado.suma W L R C (masas Y) Cuadrado.pesoMarca ↔
      ((2*r:ℝ):ℂ)^2 * ((s:ℂ) * (ordinarios Y - cruces Y) +
        Pares.sobrante W L (masas Y) / 2) = 0 := by
  intro W c
  dsimp only [marca,c]
  rw [(Cuadrado.normaliza Y.H (masas Y)).2,porCruces,← sub_eq_zero]
  push_cast
  apply iff_of_eq
  exact congrArg (fun z : ℂ => z = 0) (by ring)

end Atomos

section Normalizacion

theorem factorCubico (hd : D ∈ ReinasTerna.Puerto.sinSitio T) (ht : T.s ≠ 0) :
    (T.s:ℂ) * Paralelas.factor T D = 1/6 := by
  obtain ⟨h,h₃⟩ := formaSinSitio hd
  have hc (k : Fin D.m) : D.puertos k = 3 := by
    have := k.isLt
    have := h.uno
    rw [show k.val = 0 by omega,h₃]
  have he := (marca_mem D).mp (marcada h.marca)
  rw [Paralelas.factor,prod_congr rfl (fun k _ => congrArg pesoNudo (hc k)),
    prod_const,card_univ,Fintype.card_fin]
  have ht' : (T.s:ℂ) ≠ 0 := by exact_mod_cast ht
  calc
    _ = (T.s:ℂ) * (T.s:ℂ)⁻¹ * (1/6) := by
      norm_num [h.cero,h.uno,pesoNudo,Nat.factorial,Diagrama.pesoMarca,he,
        div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ ht',one_mul]

/-- Después de la escala exterior, cada pareja de la marca con uno de
los tres puertos del nudo pesa un sexto antes de la contracción axial. -/
theorem sexto (Y : DatosRama n s J p b B K r U L R C w)
    (hd : D ∈ ReinasTerna.Puerto.sinSitio (Balance.motor Y).T)
    {M : Finset ℕ} (hM : M ⊆ L) :
    (s:ℂ) * coeficiente Y D M = (1/6:ℂ) *
      ∑ k ∈ M with (nombre n k).1 = D.fam 0,
        if D.tipo .marca = .identidad then 1 else
          -masaEje (D.lineasMarca (Balance.motor Y).T) (D.marca.getD .R)
            (soporte n R) (soporte n C) s (nombre n k) := by
  let T := (Balance.motor Y).T
  obtain ⟨h,_⟩ := formaSinSitio hd
  have hs : (s:ℂ) * Paralelas.factor T D = 1/6 := by
    have he : (s:ℂ) = (T.s:ℂ) := by change (s:ℂ) = ((s:ℝ):ℂ); simp
    rw [he]
    exact factorCubico hd (by change (s:ℝ) ≠ 0; exact_mod_cast Y.hs.ne')
  have hm := marcada h.marca
  obtain ⟨hp,_,hn,_⟩ := v_par h.valida hm
  obtain ⟨t,ht⟩ := deNudo h hp hn
  have hz : signo D = 1 := by simp [signo,ht,Puerto.esNudo]
  dsimp only [coeficiente]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_assoc,hs]
  dsimp only [cabeza]
  rw [hz,one_mul]
  by_cases hi : D.tipo .marca = .identidad
  · obtain ⟨hk,hf⟩ := mem_filter.mp hk
    have he := (v_ident h.valida hm hi).1
    rw [ht] at he
    have hF : (nombre n k).1 = D.marca.getD .R := hf.trans he
    have hL : (nombre n k).2 ∈ D.lineasMarca T := by
      have hL' : (nombre n k).2 ∈ T.lineas (nombre n k).1 :=
        (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (nombre n k)).mpr
          ((ReinasMetas.Exterior.pertenece n k L).mpr (hM hk))
      rw [hF] at hL'
      obtain ⟨F,hF'⟩ := Option.isSome_iff_exists.mp ((marca_mem D).mp hm)
      simpa [Diagrama.lineasMarca,hF'] using hL'
    rw [if_pos hi,if_pos hi,if_pos (show D.marca.getD .R = (nombre n k).1 ∧
      (nombre n k).2 ∈ D.lineasMarca T from ⟨hF.symm,hL⟩)]
  · simp [hi]

end Normalizacion

end Trabajo
end
end ReinasRetorno.Marca
