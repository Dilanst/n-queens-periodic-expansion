import ReinasUnica

/-! Paso de las deformaciones de sitios y campos al potencial de los diagramas.
Se retienen los índices de línea y las orientaciones SK y KS hasta evaluar cada par. -/
namespace ReinasComponentes
open Finset Filter Topology ReinasCoste ReinasExtraccion ReinasRecorte
  ReinasCorrespondencia ReinasUnica ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 1200

variable {N J s : ℕ} {r K : ℝ} {f g p q : ℂ → ℂ}

/-- p se evalúa en la coordenada del disco normalizado. -/
def Ajuste (r : ℝ) (N : ℕ) (f p : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ p 0 ∧ AlRadio r N f (jet p)

theorem Ajuste.por (hf : Ajuste r N f p) (hg : Ajuste r N g q) :
    Ajuste r N (fun z => f z * g z) (fun z => p z * q z) := by
  refine ⟨hf.1.mul hg.1,?_⟩
  rw [show jet (fun z => p z * q z) = convUna (jet p) (jet q) from
    funext (jetProducto hf.1 hg.1)]
  exact hf.2.por hg.2

theorem Ajuste.mas (hf : Ajuste r N f p) (hg : Ajuste r N g q) :
    Ajuste r N (fun z => f z + g z) (fun z => p z + q z) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [show jet (fun z => p z + q z) = (fun k => jet p k + jet q k) from
    funext (jetSuma hf.1 hg.1)]
  exact hf.2.mas hg.2

theorem ajusteConst (c : ℂ) : Ajuste r N (fun _ => c) (fun _ => c) := by
  refine ⟨analyticAt_const,analyticAt_const,?_⟩
  intro k _
  cases k with
  | zero => simp
  | succ k => simp [jetConstante]

theorem ajusteSuma {ι : Type} (S : Finset ι) {f p : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, Ajuste r N (f i) (p i)) :
    Ajuste r N (fun z => ∑ i ∈ S, f i z) (fun z => ∑ i ∈ S, p i z) := by
  have ha : ∀ i ∈ S, AnalyticAt ℂ (p i) 0 := fun i hi => (h i hi).1
  refine ⟨Finset.analyticAt_sum (f:=p) S ha,?_⟩
  rw [show jet (fun z => ∑ i ∈ S, p i z) = (fun k => ∑ i ∈ S, jet (p i) k) from
    funext (jetFinito S p ha)]
  exact radioFin S f (fun i => jet (p i)) fun i hi => (h i hi).2

theorem ajusteProd {ι : Type} (S : Finset ι) {f p : ι → ℂ → ℂ}
    (h : ∀ i ∈ S, Ajuste r N (f i) (p i)) :
    Ajuste r N (fun z => ∏ i ∈ S, f i z) (fun z => ∏ i ∈ S, p i z) := by
  induction S using Finset.induction_on with
  | empty => simpa using (ajusteConst (r:=r) (N:=N) 1)
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (by simp)).por (ih fun j hj => h j (mem_insert_of_mem hj))

theorem jetMonomio (a k : ℕ) :
    jet (fun z => z^a) k = if a = k then 1 else 0 := by
  induction a generalizing k with
  | zero =>
    cases k <;> simp [jetCero,jetConstante]
  | succ a ih =>
    cases k with
    | zero => simp [jetCero]
    | succ k =>
      rw [show (fun z : ℂ => z^(a+1)) = (fun z : ℂ => z * z^a) from funext fun z => pow_succ' z a,
        jetZ (show AnalyticAt ℂ (fun z : ℂ => z^a) 0 from analyticAt_id.pow _),ih]
      simp

def genera (P : Paquete) (d : P.indice → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ P.claves, P.peso i * z^(d i)

theorem jetGenera (P : Paquete) (d : P.indice → ℕ) (k : ℕ) :
    jet (genera P d) k = ∑ i ∈ P.claves with d i = k, P.peso i := by
  unfold genera
  have ha (i : P.indice) : AnalyticAt ℂ (fun z : ℂ => z^(d i)) 0 := analyticAt_id.pow _
  rw [jetFinito P.claves (fun i z => P.peso i * z^(d i))
    (fun i _ => analyticAt_const.mul (ha i)),sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [jetEscala _ (ha i),jetMonomio]
  simp

theorem analiticaGenera (P : Paquete) (d : P.indice → ℕ) :
    AnalyticAt ℂ (genera P d) 0 :=
  Finset.analyticAt_sum (f:=fun i z => P.peso i * z^(d i)) P.claves
    (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

set_option maxHeartbeats 3200000 in
theorem ajusteJets {ι : Type} {I : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ I, AnalyticAt ℂ (F i) 0) :
    Ajuste r N (fun z => ∑ i ∈ I, (F i z - F i 0))
      (genera (jetsPaq (2*r) N I F) (fun i => i.1+1)) := by
  have hc (i) (hi : i ∈ I) : AnalyticAt ℂ (fun z => F i z - F i 0) 0 :=
    (h i hi).sub analyticAt_const
  refine ⟨analiticaGenera _ _,
    Finset.analyticAt_sum (f:=fun i z => F i z - F i 0) I hc,?_⟩
  intro k hk
  rw [jetGenera,jetFinito I _ hc,sum_filter]
  simp only [jetsPaq,sum_product]
  cases k with
  | zero => simp [jetCero]
  | succ k =>
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · rw [Finset.smul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [jetCentrado (h i hi)]
      simp [Complex.real_smul,escalon]
    · intro b _ hne
      simp [hne]

def gradoPuerto (c : Cadena) := longitud c + c.sitios.sum

section
variable {T : Tablero} {X : Campos T} (L : Etiquetas X)
    (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

def sitioZ (F : Finset Fam) (i j : Fin T.n) :=
  genera (X.sitio F i j) (fun x => L.sitio F i j x + 1)

def campoZ (i j : Linea) :=
  genera (X.campo i j) (fun x => gradoPuerto (L.campo i j x))

def parZ (d : Linea → Linea → ℂ → ℂ) (p : Puerto) (z : ℂ) : ℂ :=
  let l := D.lineaP T pos lam mu p
  let l' := D.lineaP T pos lam mu (D.par p)
  match D.tipo p, p.esNudo, (D.par p).esNudo with
  | .identidad, _, _ => D.entrada T pos lam mu p
  | .campo, false, true => -1 * d l l' z
  | .campo, true, false => -1 * d l' l z
  | .campo, _, _ => d l l' z

/-- Se aíslan los tres argumentos del emparejamiento para reducir simultáneamente
el paquete y su tipo de claves. -/
def paqueteParZ (e : ℝ) (l l' : Linea) (t : Tipo) (a b : Bool) : Paquete :=
  match id t, id a, id b with
  | .identidad, _, _ => atomoPaq e
  | .campo, false, true => escalaPaq (-1) (X.campo l l')
  | .campo, true, false => escalaPaq (-1) (X.campo l' l)
  | .campo, _, _ => X.campo l l'

def codigoParZ (e : ℝ) (l l' : Linea) (t : Tipo) (a b : Bool) :
    (paqueteParZ (X:=X) e l l' t a b).indice → Cadena := by
  unfold paqueteParZ
  cases id t <;> cases id a <;> cases id b
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact L.campo l l'
  · exact L.campo l l'
  · exact fun i => invierte (L.campo l' l i)
  · exact L.campo l l'

theorem evaluaParZ (e : ℝ) (l l' : Linea) (t : Tipo) (a b : Bool) (z : ℂ) :
    genera (paqueteParZ (X:=X) e l l' t a b)
      (fun x => gradoPuerto (codigoParZ L e l l' t a b x)) z =
    match t,a,b with
    | .identidad, _, _ => (e : ℂ)
    | .campo, false, true => -1 * campoZ L l l' z
    | .campo, true, false => -1 * campoZ L l' l z
    | .campo, _, _ => campoZ L l l' z := by
  cases t <;> cases a <;> cases b <;>
    simp [codigoParZ,paqueteParZ,campoZ,genera,atomoPaq,escalaPaq,gradoPuerto,
      elemental,invierte,longitud,mul_sum,mul_assoc]

theorem gradoIdentidadZ (e : ℝ) (l l' : Linea) (t : Tipo) (a b : Bool) (ht : t ≠ .campo) :
    ∀ x, gradoPuerto (codigoParZ L e l l' t a b x) = 0 := by
  cases t <;> cases a <;> cases b <;> first | intro x; rfl | contradiction

theorem desarmaPar (p : Puerto) (z : ℂ) :
    genera (parAbierto X D pos lam mu p)
       (fun x => gradoPuerto (leePuerto L D pos lam mu p x)) z =
      parZ D pos lam mu (campoZ L) p z :=
  evaluaParZ L (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
    (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo z

theorem gradoPares (a : ∀ p : D.primeros, (parAbierto X D pos lam mu p).indice)
    (b : ∀ i : Fin D.q, (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (grados (fichasRed L) D ⟨pos,lam,mu,b,a⟩).1 =
      (∑ i : Fin D.q, (L.sitio (D.dirs i) (pos i).1 (pos i).2 (b i) + 1)) +
      ∑ p : D.primeros, gradoPuerto (leePuerto L D pos lam mu p (a p)) := by
  let A := fichasRed L D ⟨pos,lam,mu,b,a⟩
  change gradoSitios A = _
  unfold gradoSitios
  congr 1
  have hs : enlaces D ⊆ D.primeros := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  rw [sum_subset (f:=fun p => longitud (A.cadena p) + (A.cadena p).sitios.sum) hs (by
    intro p hp hn
    have h : D.tipo p ≠ .campo := fun he =>
      hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,he,(mem_filter.mp hp).2⟩)
    have h0 : ∀ x, gradoPuerto (leePuerto L D pos lam mu p x) = 0 :=
      gradoIdentidadZ L (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
        (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo h
    change gradoPuerto (if h : p ∈ D.primeros then leePuerto L D pos lam mu p (a ⟨p,h⟩)
      else elemental) = 0
    rw [dif_pos hp,h0])]
  rw [← sum_attach D.primeros (fun p => longitud (A.cadena p) + (A.cadena p).sitios.sum),
    ← univ_eq_attach]
  refine sum_congr rfl fun p _ => ?_
  change gradoPuerto (if h : p.val ∈ D.primeros then leePuerto L D pos lam mu p.val
    (a ⟨p.val,h⟩) else elemental) = _
  rw [dif_pos p.property]

abbrev SitiosZ (T : Tablero) := Finset Fam → Fin T.n → Fin T.n → ℂ → ℂ
abbrev AristasZ := Linea → Linea → ℂ → ℂ

def terminoZ (x : SitiosZ T) (d : AristasZ) (z : ℂ) :=
  (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T : ℝ) : ℂ) *
    ((∏ i : Fin D.q, x (D.dirs i) (pos i).1 (pos i).2 z) *
      ∏ p : D.primeros, parZ D pos lam mu d p z)

def contraccionZ (x : SitiosZ T) (d : AristasZ) (z : ℂ) :=
  ((1 / ((D.q.factorial : ℝ)*D.m.factorial) : ℝ) : ℂ) *
    ∑ p : Fin D.q → Fin T.n × Fin T.n,
      ∑ l ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)),
        ∑ u ∈ D.lineasMarca T, terminoZ D p l u x d z

theorem generaProducto {ι : Type} [Fintype ι] (A : ι → Paquete)
    (d : ∀ i, (A i).indice → ℕ) (z : ℂ) :
    genera (prodPaq A) (fun v => ∑ i, d i (v i)) z =
      ∏ i, genera (A i) (d i) z := by
  simp only [genera,prodPaq,prod_univ_sum,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem generaCruce (A B : Paquete) (f : A.indice → ℕ) (g : B.indice → ℕ) (z : ℂ) :
    genera (cruzaPaq A B) (fun v => f v.1 + g v.2) z =
      genera A f z * genera B g z := by
  simp only [genera,cruzaPaq,sum_product,sum_mul]
  simp only [mul_sum,pow_add]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem generaTermino (z : ℂ) :
    genera (terminoAbierto X D pos lam mu)
      (fun v => (grados (fichasRed L) D ⟨pos,lam,mu,v⟩).1) z =
    terminoZ D pos lam mu (sitioZ L) (campoZ L) z := by
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  let B := fun p : D.primeros => parAbierto X D pos lam mu p
  let f := fun (i : Fin D.q) (v : (A i).indice) =>
    L.sitio (D.dirs i) (pos i).1 (pos i).2 v + 1
  let g := fun (p : D.primeros) (v : (B p).indice) => gradoPuerto (leePuerto L D pos lam mu p v)
  have hdeg : (fun v : (terminoAbierto X D pos lam mu).indice =>
      (grados (fichasRed L) D ⟨pos,lam,mu,v⟩).1) =
      (fun v : (cruzaPaq (prodPaq A) (prodPaq B)).indice =>
        (∑ i, f i (v.1 i)) + ∑ p, g p (v.2 p)) := by
    funext v
    exact gradoPares L D pos lam mu v.2 v.1
  have esc (c : ℂ) (P : Paquete) (d : P.indice → ℕ) :
      genera (escalaPaq c P) d z = c * genera P d z := by
    simp only [genera,escalaPaq,mul_sum,mul_assoc]
  have hm := generaCruce (prodPaq A) (prodPaq B) (fun v => ∑ i, f i (v i))
    (fun v => ∑ p, g p (v p)) z
  rw [generaProducto A f, generaProducto B g] at hm
  unfold terminoZ
  have hp : (∏ p, genera (B p) (g p) z) =
      ∏ p : D.primeros, parZ D pos lam mu (campoZ L) p z :=
    prod_congr rfl fun p _ => desarmaPar L D pos lam mu p z
  rw [hp] at hm
  rw [hdeg]
  exact (esc (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T : ℝ) : ℂ)
    (cruzaPaq (prodPaq A) (prodPaq B))
    (fun v => (∑ i, f i (v.1 i)) + ∑ p, g p (v.2 p))).trans
    (congrArg (fun x => (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
      D.pesoMarca T : ℝ) : ℂ) * x) hm)

theorem desarmaRed (z : ℂ) :
    genera (redAbierta X D) (fun i => (grados (fichasRed L) D i).1) z =
      contraccionZ D (sitioZ L) (campoZ L) z := by
  unfold genera contraccionZ
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => sum_congr rfl fun u _ => ?_
  rw [← generaTermino L D p l u]
  simp only [genera,mul_sum,mul_assoc]


end

section
variable {T : Tablero} {X : Campos T} {L : Etiquetas X} {x : SitiosZ T} {d : AristasZ}
    (hx : ∀ F i j, Ajuste r N (x F i j) (sitioZ L F i j))
    (hd : ∀ i j, Ajuste r N (d i j) (campoZ L i j))

include hd in
theorem ajustePar (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
    Ajuste r N (parZ D pos lam mu d p) (parZ D pos lam mu (campoZ L) p) := by
  unfold parZ
  cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo <;>
    first | exact ajusteConst _ | exact hd _ _ | exact (ajusteConst _).por (hd _ _)

include hx hd in
theorem ajusteRed (D : Diagrama) :
    Ajuste r N (contraccionZ D x d)
      (genera (redAbierta X D) (fun i => (grados (fichasRed L) D i).1)) := by
  rw [funext (desarmaRed L D)]
  unfold contraccionZ
  apply (ajusteConst _).por
  apply ajusteSuma
  intro pos _
  apply ajusteSuma
  intro lam _
  apply ajusteSuma
  intro mu _
  unfold terminoZ
  apply (ajusteConst _).por
  apply Ajuste.por
  · exact ajusteProd _ fun _ _ => hx _ _ _
  · exact ajusteProd _ fun p _ => ajustePar hd D pos lam mu p

def conjuntoZ (x : SitiosZ T) (d : AristasZ) (S : Finset Diagrama) (z : ℂ) :=
  ∑ D ∈ S, contraccionZ D x d z

include hx hd in
theorem radioConjunto (S : Finset Diagrama) :
    AlRadio r N (conjuntoZ x d S) (leeRed X (grados (fichasRed L)) S) := by
  unfold conjuntoZ leeRed
  apply radioFin
  intro D _
  have h := (ajusteRed hx hd D).2
  simp only [show jet (genera (redAbierta X D)
    (fun i => (grados (fichasRed L) D i).1)) = _ from
      funext (jetGenera (redAbierta X D) (fun i => (grados (fichasRed L) D i).1))] at h
  exact h

def UZ (x : SitiosZ T) (d : AristasZ) (j : ℕ) :=
  conjuntoZ x d (sumasFinitas j T).1.choose

def VZ (x : SitiosZ T) (d : AristasZ) (j : ℕ) :=
  conjuntoZ x d (sumasFinitas j T).2.choose

def lazosZ (x : SitiosZ T) (d : AristasZ) (J : ℕ) :=
  campoOrden (UZ x d) (VZ x d) J

def potencialZ (s J : ℕ) (w c : ℂ → ℂ) (x : SitiosZ T) (d : AristasZ) (z : ℂ) :=
  logPlano s + (w z - w 0) + (c z - c 0) + (lazosZ x d J z - lazosZ x d J 0)

theorem planoZ (s J : ℕ) (w c : ℂ → ℂ) (x : SitiosZ T) (d : AristasZ) :
    potencialZ s J w c x d 0 = logPlano s := by simp [potencialZ]

theorem sumaCiclosZ (u v : ℕ → ℂ → ℂ) (c : ℂ → ℂ) (J : ℕ) (z : ℂ) :
    campoOrden (fun j t => u j t + if j = 0 then c t else 0) v J z =
      campoOrden u v J z + c z := by
  have h : ∀ j, filaCampo (fun j t => u j t + if j = 0 then c t else 0) v j z =
      filaCampo u v j z + if j = 0 then c z else 0 := by
    intro j
    unfold filaCampo
    ring
  simp only [campoOrden,h,sum_add_distrib]
  simp

/-- El paso al potencial sólo necesita las entradas de sitio, el núcleo de dos
líneas y el término de ciclos puros. No se presuponen jets de diagramas. -/
theorem campoPorEntradas (M : Motor s K) {x : SitiosZ M.T} {d : AristasZ}
    {c : ℂ → ℂ} (w : ℂ → ℂ) (J : ℕ)
    (hx : ∀ F i j, Ajuste r N (x F i j) (sitioZ M.etiquetas F i j))
    (hd : ∀ i j, Ajuste r N (d i j) (campoZ M.etiquetas i j))
    (hc : AlRadio r N c (olvidaG M.ciclos)) :
    CampoConexo M (potencialZ s J w c x d) w r J N := by
  refine ⟨fun j t => UZ x d j t + if j = 0 then c t else 0,VZ x d,?_,?_,?_⟩
  · intro j _
    unfold sinMarcaUna
    apply (radioConjunto hx hd _).mas
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact hc
    · simp only [if_neg hj]
      exact ⟨analyticAt_const,fun k _ => by rw [jetNulo,smul_zero]⟩
  · intro j _
    exact radioConjunto hx hd _
  · apply Eventually.of_forall
    intro z
    simp only [relativo,planoZ,sumaCiclosZ]
    unfold potencialZ lazosZ
    ring

end

/-! La variable principal se normaliza a radio 2r. La perturbación de cada
entrada se toma respecto de su valor en el fondo. -/
section
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    {h : AristasZ}

def caminoZ (h : AristasZ) : ℕ → AristasZ
  | 0 => fun i j _ => valorB β 1 i j
  | l+1 => fun i j z =>
      ∑ k ∈ S, (∑ u ∈ S, caminoZ h l i u z * h u k z) * valorB β 1 k j

def aristaZ (E : MatPaq) (h : AristasZ) (N : ℕ) (i j : Linea) (z : ℂ) : ℂ :=
  totalPaq (E i j) + ∑ l ∈ range N, (-1:ℂ)^l * caminoZ S β h (l+1) i j z

def ciclosZ (h : AristasZ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ range N, ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
    ∑ i ∈ S, ∑ j ∈ S, caminoZ S β h l i j z * h j i z

variable (hh : ∀ i j, Ajuste r N (h i j) (fun z => valorH δ z i j))
include hh

theorem ajusteCamino (l : ℕ) (i j : Linea) :
    Ajuste r N (caminoZ S β h l i j) (fun z => valorCamino S β δ z 1 l i j) := by
  induction l generalizing i j with
  | zero =>
    simp only [caminoZ,valorInicial]
    exact ajusteConst _
  | succ l ih =>
    simp only [caminoZ,valorPaso]
    apply ajusteSuma
    intro k _
    apply Ajuste.por _ (ajusteConst _)
    exact ajusteSuma S fun u _ => (ih i u).por (hh u k)

theorem ajusteArista (E : MatPaq) (i j : Linea) (m : ℕ) :
    Ajuste r N (aristaZ S β E h m i j)
      (genera (arista S E B H m i j) (fun x => gradoPuerto (leeArista S E β δ m i j x))) := by
  have e : genera (arista S E B H m i j) (fun x => gradoPuerto (leeArista S E β δ m i j x)) =
      fun z => valorArista S E β δ m z 1 i j := by
    funext z
    simp only [genera,valorArista,gradoPuerto,monomio,one_pow,mul_one]
  rw [e]
  simp only [aristaZ,valorAristaFirma,mul_one]
  apply (ajusteConst _).mas
  exact ajusteSuma _ fun l _ => (ajusteConst _).por (ajusteCamino S β δ hh (l+1) i j)

theorem radioCiclos (m : ℕ) :
    AlRadio r N (ciclosZ S β h m) (olvidaG (ciclosTraza S β δ m)) := by
  let P := serieTrazas S B H m
  let d := gradosTraza S β δ m
  have e : genera P (fun x => (d x).1) = fun z => valorTrazas S β δ m z 1 := by
    funext z
    simp only [genera,valorTrazas,d,P,one_pow,mul_one]
  have hp : Ajuste r N (ciclosZ S β h m) (genera P (fun x => (d x).1)) := by
    rw [e]
    simp only [ciclosZ,valorTrazasFirma]
    apply ajusteSuma
    intro l _
    apply (ajusteConst _).por
    apply ajusteSuma
    intro i _
    exact ajusteSuma S fun j _ => (ajusteCamino S β δ hh l i j).por (hh j i)
  refine ⟨hp.2.1,?_⟩
  intro k hk
  rw [hp.2.2 k hk,jetGenera]
  let G := P.claves.image (fun x => (d x).2)
  rw [← evaluaPorGrado P d k G (fun i hi _ => mem_image_of_mem _ hi)]
  symm
  apply tsum_eq_sum
  intro g hg
  unfold ciclosTraza porGrados
  refine sum_eq_zero fun x hx => ?_
  have he : d x = (k,g) := (mem_filter.mp hx).2
  exact (hg (mem_image.mpr ⟨x,(mem_filter.mp hx).1,congrArg Prod.snd he⟩)).elim

end

/-- La deformación a orden N del resolvente y de la traza da exactamente
el campo conexo del motor de los discos. El corte en la longitud de los
caminos se hace antes del producto de marcas y es independiente de J. -/
theorem campoDesdeDiscos {ι κ : Type} {S R₀ C₀ : Finset Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) ≤ T.s)
    (hc₀ : (C₀.card:ℝ) ≤ T.s)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (h : Incidencias S I Y R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N J : ℕ) (w : ℂ → ℂ) :
    let M := desdeCampos T he hs hn hl hk ha hr₀ hc₀ hr hp hh hb hu hk' I Y h O X hd hx N
    let β := tramosTorres R₀ C₀ T.s
    let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
    let x : SitiosZ M.T := fun F i j z => ∑ a ∈ O, (X F i j a z - X F i j a 0)
    CampoConexo M (potencialZ s J w (ciclosZ S β H N) x
      (aristaZ S β (eTorres R₀ C₀ T.s) H N)) w r J N := by
  intro M β H x
  let δ : GradosH (hPaq (2*r) N I Y) := fun _ _ q => q.1
  have hH (i j : Linea) : Ajuste r N (H i j) (fun z => valorH δ z i j) :=
    ajusteJets (F:=Y i j) (I:=I) (fun a ha =>
      (h.regular i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  refine campoPorEntradas M w J ?_ ?_ ?_
  · intro F i j
    exact ajusteJets (F:=X F i j) (I:=O) (fun a ha =>
      (hd F i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  · intro i j
    exact ajusteArista S β δ hH (eTorres R₀ C₀ T.s) i j N
  · exact radioCiclos S β δ hH N


/-- Se exige convergencia sobre un círculo fijo, para cada entrada. La longitud
puede superar tanto el grado de Taylor como el coste de los diagramas. -/
def LimiteCircular (p : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ DifferentiableOn ℂ f (Metric.closedBall 0 R) ∧
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ m ≥ n,
      DifferentiableOn ℂ (p m) (Metric.closedBall 0 R) ∧
      ∀ z : ℂ, ‖z‖ = R → ‖f z - p m z‖ ≤ ε

theorem radioLimite {p : ℕ → ℂ → ℂ} {A : SerieUna} (h : LimiteCircular p f)
    (hp : ∀ m ≥ N, AlRadio r N (p m) A) : AlRadio r N f A := by
  obtain ⟨R,hr,hd,hl⟩ := h
  have hf := hd.analyticAt (Metric.closedBall_mem_nhds _ hr)
  refine ⟨hf,?_⟩
  intro k hk
  by_contra hn
  let v := ((2*r)^k) • jet f k - A k
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let C := ‖(2*r)^k‖
  have hc : 0 ≤ C := norm_nonneg _
  obtain ⟨m,hm,hd',he⟩ := hl (‖v‖ * R^k / (C+1)) (by positivity) N
  have ha := (hp m hm).1
  have hj : jet (fun z => f z - p m z) k = jet f k - jet (p m) k := by
    simp only [show ∀ x y : ℂ, x-y=x+(-1)*y by intros; ring]
    have hn' : AnalyticAt ℂ (fun z => -1 * p m z) 0 := analyticAt_const.mul ha
    rw [jetSuma hf hn',jetEscala (-1) ha]
  have ht := cauchyDeJet (f:=fun z => f z - p m z) hr (hd.sub hd') he k
  rw [hj] at ht
  have hle : ‖v‖ ≤ C * (‖v‖ * R^k / (C+1) / R^k) := by
    have ev : v = ((2*r)^k) • (jet f k - jet (p m) k) := by
      rw [smul_sub,(hp m hm).2 k hk]
    conv_lhs => rw [ev,norm_smul]
    exact mul_le_mul_of_nonneg_left ht hc
  have e : C * (‖v‖ * R^k / (C+1) / R^k) = C * ‖v‖ / (C+1) := by
    field_simp
    ring
  rw [e,le_div_iff₀ (by positivity)] at hle
  nlinarith

section
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    {h : AristasZ}

theorem cortaAristaZ (E : MatPaq) (i j : Linea) (m k : ℕ) (hk : k ≤ m) :
    jet (genera (arista S E B H m i j)
      (fun x => gradoPuerto (leeArista S E β δ m i j x))) k =
    jet (genera (arista S E B H k i j)
      (fun x => gradoPuerto (leeArista S E β δ k i j x))) k := by
  rw [jetGenera,jetGenera]
  simp only [arista,unePaq,sum_filter,sum_sigma]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hk)) ?_
  intro l _ hl
  apply sum_eq_zero
  intro x _
  apply if_neg
  intro he
  have hlen := longitudArista S E β δ m i j ⟨l,x⟩
  change longitud (leeArista S E β δ m i j ⟨l,x⟩) = l at hlen
  change gradoPuerto (leeArista S E β δ m i j ⟨l,x⟩) = k at he
  unfold gradoPuerto at he
  rw [mem_range] at hl
  omega

variable (hh : ∀ i j, Ajuste r N (h i j) (fun z => valorH δ z i j))
include hh

theorem limiteAristaZ (E : MatPaq) (i j : Linea)
    (hf : LimiteCircular (fun m => aristaZ S β E h m i j) f) :
    Ajuste r N f
      (genera (arista S E B H N i j) (fun x => gradoPuerto (leeArista S E β δ N i j x))) := by
  refine ⟨(ajusteArista S β δ hh E i j N).1, radioLimite hf ?_⟩
  intro m hm
  have ha := (ajusteArista S β δ hh E i j m).2
  refine ⟨ha.1,?_⟩
  intro k hk
  rw [ha.2 k hk,cortaAristaZ S β δ E i j m k (hk.trans hm),cortaAristaZ S β δ E i j N k hk]

theorem limiteCiclosZ (hf : LimiteCircular (ciclosZ S β h) f) :
    AlRadio r N f (olvidaG (ciclosTraza S β δ N)) := by
  apply radioLimite hf
  intro m hm
  have ha := radioCiclos S β δ hh m
  refine ⟨ha.1,?_⟩
  intro k hk
  rw [ha.2 k hk]
  unfold olvidaG
  exact tsum_congr fun g =>
    (cortaCiclos S β δ m k g (hk.trans hm)).trans (cortaCiclos S β δ N k g hk).symm
end

theorem campoPorConvergencia {ι κ : Type} {S R₀ C₀ : Finset Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) ≤ T.s)
    (hc₀ : (C₀.card:ℝ) ≤ T.s)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (h : Incidencias S I Y R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N J : ℕ) (w : ℂ → ℂ) :
    let M := desdeCampos T he hs hn hl hk ha hr₀ hc₀ hr hp hh hb hu hk' I Y h O X hd hx N
    let β := tramosTorres R₀ C₀ T.s
    let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
    let x : SitiosZ M.T := fun F i j z => ∑ a ∈ O, (X F i j a z - X F i j a 0)
    ∀ d : AristasZ, ∀ c : ℂ → ℂ,
      (∀ i j, LimiteCircular (fun m => aristaZ S β (eTorres R₀ C₀ T.s) H m i j) (d i j)) →
      LimiteCircular (ciclosZ S β H) c →
      CampoConexo M (potencialZ s J w c x d) w r J N := by
  intro M β H x d c hlim hdet
  let δ : GradosH (hPaq (2*r) N I Y) := fun _ _ q => q.1
  have hH (i j : Linea) : Ajuste r N (H i j) (fun z => valorH δ z i j) :=
    ajusteJets (F:=Y i j) (I:=I) (fun a ha =>
      (h.regular i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  refine campoPorEntradas M w J ?_ ?_ ?_
  · intro F i j
    exact ajusteJets (F:=X F i j) (I:=O) (fun a ha =>
      (hd F i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  · intro i j
    exact limiteAristaZ S β δ hH (eTorres R₀ C₀ T.s) i j (hlim i j)
  · exact limiteCiclosZ S β δ hH hdet

/-! La especialización a valores reales usa la definición de B del tablero
y no una segunda definición de la suma de diagramas. -/
section
variable {T : Tablero} {x : SitiosZ T} {d : AristasZ} {z : ℂ}
    {a : Fin T.n → Fin T.n → ℝ} {b : Linea → Linea → ℝ}
    (hx : ∀ F i j, x F i j z = (a i j : ℂ))
    (hd : ∀ i j, d i j z = (b i j : ℂ))

def tableroZ (T : Tablero) (a : Fin T.n → Fin T.n → ℝ) (b : Linea → Linea → ℝ) : Tablero :=
  { T with x := a, d := b }

include hd in
theorem parEnReal (a : Fin T.n → Fin T.n → ℝ) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
    parZ D pos lam mu d p z = (D.entrada (tableroZ T a b) pos lam mu p : ℂ) := by
  unfold parZ Diagrama.entrada
  cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo <;>
    simp [tableroZ,hd] <;> rfl

include hx hd in
theorem contraccionEnReal (D : Diagrama) :
    contraccionZ D x d z = (valor (tableroZ T a b) D : ℂ) := by
  unfold contraccionZ valor
  simp only [Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => sum_congr rfl fun mu _ => ?_
  unfold terminoZ
  have ep : (∏ p : D.primeros, parZ D pos lam mu d p z) =
      ∏ p ∈ D.primeros, (D.entrada (tableroZ T a b) pos lam mu p : ℂ) := by
    rw [← prod_attach D.primeros (fun p => (D.entrada (tableroZ T a b) pos lam mu p : ℂ)),
      ← univ_eq_attach]
    exact prod_congr rfl fun p _ => parEnReal hd a D pos lam mu p
  rw [ep]
  simp only [hx,Complex.ofReal_mul,Complex.ofReal_prod]
  change _ = (∏ i, (a (pos i).1 (pos i).2 : ℂ)) *
      (∏ κ : Fin D.m, (pesoNudo (D.puertos κ) : ℂ)) * (D.pesoMarca T : ℂ) * _
  ring

include hx hd in
theorem UVEnReal (j : ℕ) :
    UZ x d j z = (ReinasCoste.U j (tableroZ T a b) : ℂ) ∧
    VZ x d j z = (ReinasCoste.V j (tableroZ T a b) : ℂ) := by
  let P := tableroZ T a b
  have eu : (sumasFinitas j T).1.choose = (sumasFinitas j P).1.choose := by
    ext D
    rw [(sumasFinitas j T).1.choose_spec.1 D,(sumasFinitas j P).1.choose_spec.1 D]
  have ev : (sumasFinitas j T).2.choose = (sumasFinitas j P).2.choose := by
    ext D
    rw [(sumasFinitas j T).2.choose_spec.1 D,(sumasFinitas j P).2.choose_spec.1 D]
  constructor
  · unfold UZ conjuntoZ
    rw [(sumasFinitas j P).1.choose_spec.2,Complex.ofReal_sum,eu]
    exact sum_congr rfl fun D _ => contraccionEnReal hx hd D
  · unfold VZ conjuntoZ
    rw [(sumasFinitas j P).2.choose_spec.2,Complex.ofReal_sum,ev]
    exact sum_congr rfl fun D _ => contraccionEnReal hx hd D

include hx hd in
theorem lazosEnReal (J : ℕ) :
    lazosZ x d J z = ((∑ j ∈ range (J+1), ReinasCoste.B j (tableroZ T a b) : ℝ) : ℂ) := by
  let P := tableroZ T a b
  have ec (l : List ℕ) : cadenas (VZ x d) l z =
      ((l.map fun i => ReinasCoste.V i P).prod : ℂ) := by
    induction l with
    | nil => simp [cadenas]
    | cons i l ih => simp only [cadenas,(UVEnReal hx hd i).2,ih,List.map_cons,List.prod_cons,
        Complex.ofReal_mul,P]
  have el (ls : List (List ℕ)) : (ls.map fun l => cadenas (VZ x d) l z).sum =
      (((ls.map fun l => (l.map fun i => ReinasCoste.V i P).prod).sum : ℝ) : ℂ) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons,List.sum_cons,Complex.ofReal_add]
      exact congrArg₂ (· + ·) (ec l) ih
  unfold lazosZ campoOrden
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [filaCampo,ReinasCoste.B,(UVEnReal hx hd j).1,Complex.ofReal_add,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [el]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_natCast,P]

end

open ReinasOperador in
/-- Retirada del calibre tras el cotejo. Las sumas conexas y los productos
marcados se construyen a partir de las entradas individuales. -/
theorem realizaPotencial {U : Atomos} {L R C : Finset ℕ} {n : ℕ}
    {b ρ B : ℝ} {x w : Finset ℕ → ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (M : Motor s K) {y : SitiosZ M.T} {d : AristasZ} {c : ℂ → ℂ}
    (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hd : Disco U L x s ρ B) (hc : 32*r*baseDisco ρ B ≤ 1)
    (h : Canon.cotejo M U L R C x r (ordenInsercion J n)
      (gradoAux (ordenInsercion J n) J))
    (hy : ∀ F i j, Ajuste r (ordenInsercion J n) (y F i j) (sitioZ M.etiquetas F i j))
    (ha : ∀ i j, Ajuste r (ordenInsercion J n) (d i j) (campoZ M.etiquetas i j))
    (ht : AlRadio r (ordenInsercion J n) c (olvidaG M.ciclos)) :
    Realiza U L w (fun z => potencialZ s J (accion U x) c y d z - sumaCampo L v z) r b K J n := by
  refine realizaUnica M hs hb hn H ho hv hcal hd hc h ?_ ?_
  · simp only [sub_add_cancel,planoZ]
  · simpa only [sub_add_cancel] using (campoPorEntradas M (accion U x) J hy ha ht)


end
end ReinasComponentes
