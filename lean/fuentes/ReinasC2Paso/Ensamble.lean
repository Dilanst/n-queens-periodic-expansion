import ReinasCierreDos

/-! Paso de los primeros puertos a los enlaces de campo.
Los dos extremos se siguen por separado hasta aplicar la simetría física. -/
namespace ReinasC2Paso.Ensamble
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos
open ReinasComponentes (paqueteParZ codigoParZ)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2800

abbrev Perfil := Bool × Bool

theorem revTramos (c : Cadena) : (tramos (invierte c)).card = (tramos c).card := by
  refine card_bij (fun i _ => longitud c - i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_,h⟩ := mem_filter.mp hi
    change longitud c - i ∈ tramos c
    rw [tramos,mem_filter,mem_range]
    exact ⟨by omega,by simpa only [invierte,longitud,List.length_reverse] using h⟩
  · intro i hi j hj he
    have h := mem_range.mp (mem_filter.mp hi).1
    have h' := mem_range.mp (mem_filter.mp hj).1
    rw [(invierteExtremos c).1] at h h'
    change longitud c - i = longitud c - j at he
    omega
  · intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    have hle := mem_range.mp hj
    have he : longitud c - (longitud c - j) = j := by omega
    refine ⟨longitud c - j,?_,he⟩
    rw [tramos,mem_filter,mem_range,(invierteExtremos c).1]
    exact ⟨by omega,by simpa only [invierte,he] using h⟩

def monomio (t : Perfil) (c : Cadena) : Dos :=
  if perfil c = t then letra (longitud c + c.sitios.sum) (tramos c).card else 0

theorem revMono (t : Perfil) (c : Cadena) :
    monomio t (invierte c) = monomio t.swap c := by
  have hf : perfil (invierte c) = (perfil c).swap := by
    obtain ⟨_,h,g⟩ := invierteExtremos c
    simp only [perfil,h,g,Prod.swap_prod_mk]
  have he : (perfil c).swap = t ↔ perfil c = t.swap := by
    rw [← Prod.swap_inj,Prod.swap_swap]
  rw [monomio,monomio,hf,if_congr he rfl rfl,revTramos,(invierteExtremos c).1]
  simp [invierte]

def signo (a b : Bool) : ℂ := if a = b then 1 else -1

section Generico
variable {T : Tablero} {X : Campos T} (L : Etiquetas X)

def tablaCampo (t : Perfil) (i j : Linea) : Dos :=
  ∑ x ∈ (X.campo i j).claves, fija ((X.campo i j).peso x) * monomio t (L.campo i j x)

def factorPuerto (t : Perfil) (e : ℝ) (i j : Linea) (k : Tipo) (a b : Bool) : Dos :=
  let P := paqueteParZ (X:=X) e i j k a b
  ∑ x ∈ P.claves, fija (P.peso x) *
    (if k = .campo then monomio t (codigoParZ L e i j k a b x) else 1)

/-- La inversión afecta al perfil además de la pareja de líneas. -/
theorem orienta (t : Perfil) (e : ℝ) (i j : Linea) (k : Tipo) (a b : Bool) :
    factorPuerto L t e i j k a b =
      if k = .campo then
        fija (signo a b) * (if a = true ∧ b = false then tablaCampo L t.swap j i
          else tablaCampo L t i j)
      else fija e := by
  cases k <;> cases a <;> cases b <;>
    simp [factorPuerto,paqueteParZ,codigoParZ,signo,atomoPaq,escalaPaq,
      tablaCampo,revMono,map_mul,mul_assoc]

end Generico

section Simetria
variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (E : MatPaq) (N : ℕ)

def Simetrico : Prop :=
  (∀ i j, totalPaq (E i j) = totalPaq (E j i)) ∧
  (∀ p i j, tramo β p i j = tramo β p j i) ∧
  (∀ i j, sitio δ i j = sitio δ j i)

theorem alterna {ι : Type} [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι Dos) (l : ℕ) :
    (M*A)^l * M = M * (A*M)^l := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ',Matrix.mul_assoc,ih,pow_succ',Matrix.mul_assoc,Matrix.mul_assoc]

theorem revCadena (hs : Simetrico β δ E) (p q : Bool → Dos) (l : ℕ) :
    (matriz S (cadena S β δ p q (l+1))).transpose =
    matriz S (cadena S β δ q p (l+1)) := by
  have hb (f : Bool → Dos) :
      (matriz S (tramo β f)).transpose = matriz S (tramo β f) :=
    Matrix.ext fun i j => hs.2.1 f j i
  have hh : (matriz S (sitio δ)).transpose = matriz S (sitio δ) :=
    Matrix.ext fun i j => hs.2.2 j i
  have h0 : (matriz S (base β)).transpose = matriz S (base β) := by
    rw [← show tramo β 1 = base β by funext i j; simp [tramo,base],hb]
  rw [anadeMat,enlace,anadeMat,enlace]
  simp only [Matrix.transpose_mul, Matrix.transpose_pow, hb,hh,h0,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (matriz S (sitio δ)) (matriz S (tramo β p)),alterna]
  simp only [Matrix.mul_assoc]

theorem simetrica (hs : Simetrico β δ E) (t : Perfil) (i j : S) :
    dos (tabla S β δ E N t.swap j i) = dos (tabla S β δ E N t i j) := by
  rw [leePerfil,leePerfil,abre,abre]
  congr 1
  · rw [directa,directa,hs.1]
    simp only [mon,elemental,Prod.fst_swap,Prod.snd_swap]
    ring
  refine sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  exact congrFun (congrFun (revCadena S β δ E hs (punta t.2) (punta t.1) l) i) j

theorem campoFisico (T : Tablero) (K : ℝ)
    (x : Finset Fam → Fin T.n → Fin T.n → Paquete)
    (dx : ∀ F i j, (x F i j).indice → ℕ)
    (t : Perfil) (i j : Linea) :
    tablaCampo (etiquetasFisicas T K x S E N β δ dx) t i j = dos (tabla S β δ E N t i j) := by
  rw [tabla,polinomio]
  simp only [tablaCampo,etiquetasFisicas,camposCaminos,seleccion,cuentaArista,sum_filter,
    monomio,mul_ite,mul_zero]

end Simetria

section Perfiles
variable {D : Diagrama} (o : Fin D.q → ℕ) (t : ↥(enlaces D) → Perfil)

def bit (p : Puerto) : Perfil := if h : p ∈ enlaces D then t ⟨p,h⟩ else (false,false)

def selecciona (p : Puerto) (c : Cadena) : Dos :=
  if D.tipo p = .campo then monomio (bit t p) c else 1

theorem primeros (y : Ficha D) :
    (∏ p : ↥D.primeros, selecciona t p (y.cadena p)) =
    ∏ p : ↥(enlaces D), monomio (t p) (y.cadena p) := by
  have h : enlaces D ⊆ D.primeros := fun _ hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have h0 (p) (hp : p ∈ D.primeros) (hn : p ∉ enlaces D) :
      selecciona t p (y.cadena p) = 1 := by
    have hk : D.tipo p ≠ .campo := fun he =>
      hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,he,(mem_filter.mp hp).2⟩)
    simp [selecciona,hk]
  have h1 (U : Finset Puerto) :
      (∏ p : ↥U, selecciona t p (y.cadena p)) = ∏ p ∈ U, selecciona t p (y.cadena p) := by
    rw [← prod_attach U (fun p => selecciona t p (y.cadena p)),← univ_eq_attach]
  rw [h1,← prod_subset h h0,← h1]
  exact prod_congr rfl fun p _ => by
    simp only [selecciona,if_pos (mem_filter.mp p.property).2.1,bit,dif_pos p.property]

theorem separa (hv : D.Valido) (y : Ficha D) (ho : y.orden = o) :
    u^(libres (molde o t)).card *
        (if perfiles y = t then letra (gradoSitios y) (gradoAuxiliar y) else 0) =
      letra (inserciones (molde o t)) (marcaIdentidad (molde o t)).card *
        ∏ p : ↥D.primeros, selecciona t p (y.cadena p) := by
  rw [primeros]
  by_cases he : perfiles y = t
  · have hp (p : ↥(enlaces D)) : perfil (y.cadena p) = t p := congrFun he p
    obtain ⟨hl,hm⟩ := correcciones hv y (molde o t) fun p h =>
      congrFun (he.trans (perfilMolde o t).symm) ⟨p,h⟩
    have hg := (gradoSinTruncar y hv).1
    rw [hl,hm] at hg
    have hs : gradoSitios y = inserciones (molde o t) +
        ∑ p : ↥(enlaces D), (longitud (y.cadena p) + (y.cadena p).sitios.sum) := by
      rw [gradoSitios,ho,← sum_attach (enlaces D)
        (fun v => longitud (y.cadena v) + (y.cadena v).sitios.sum),← univ_eq_attach]
      rfl
    rw [paresElementales,← sum_attach (enlaces D)
      (fun v => (tramos (y.cadena v)).card),← univ_eq_attach] at hg
    simp only [if_pos he,monomio,hp,if_true,letra,prod_mul_distrib,prod_pow_eq_pow_sum]
    simpa only [one_mul,letra] using desliza (molde o t) 1 hs hg
  · have hn : ∃ p : ↥(enlaces D), perfil (y.cadena p) ≠ t p :=
      not_forall.mp fun h => he (funext h)
    obtain ⟨p,hp⟩ := hn
    rw [if_neg he,mul_zero,prod_eq_zero (mem_univ p) (show monomio (t p) (y.cadena p) = 0
      by rw [monomio,if_neg hp]),mul_zero]

end Perfiles

theorem abreProd {ι : Type} [Fintype ι] (P : ι → Paquete)
    (f : ∀ i, (P i).indice → Dos) :
    (∏ i, ∑ a ∈ (P i).claves, f i a) =
      ∑ x ∈ (prodPaq P).claves, ∏ i, f i (x i) :=
  prod_univ_sum (fun i => (P i).claves) f

section ConPuertos
variable {T : Tablero} {X : Campos T} (L : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

def sitios := prodPaq fun k : Fin D.q => X.sitio (D.dirs k) (pos k).1 (pos k).2
def puertos := prodPaq fun p : ↥D.primeros => parAbierto X D pos lam mu p

variable (b : (sitios (X:=X) D pos).indice) (t : ↥(enlaces D) → Perfil)

def orden := fun k : Fin D.q => L.sitio (D.dirs k) (pos k).1 (pos k).2 (b k)
def original (a : (puertos (X:=X) D pos lam mu).indice) :=
  fichasRed L D ⟨pos,lam,mu,b,a⟩

def porPerfil : Dos :=
  let P := puertos (X:=X) D pos lam mu
  ∑ a ∈ P.claves, fija (P.peso a) *
    (if perfiles (original L D pos lam mu b a) = t then
      letra (gradoSitios (original L D pos lam mu b a)) (gradoAuxiliar (original L D pos lam mu b a))
    else 0)

def factor (p : Puerto) :=
  factorPuerto L (bit t p) (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
    (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo

theorem abrePerfil (hv : D.Valido) :
    let z := molde (orden L D pos b) t
    u^(libres z).card * porPerfil L D pos lam mu b t =
    letra (inserciones z) (marcaIdentidad z).card *
      ∏ p : ↥D.primeros, factor L D pos lam mu t p := by
  let P := fun p : ↥D.primeros => parAbierto X D pos lam mu p
  let z := molde (orden L D pos b) t
  have hf (p : ↥D.primeros) : factor L D pos lam mu t p =
      ∑ i ∈ (P p).claves, fija ((P p).peso i) *
        selecciona t p (leePuerto L D pos lam mu p i) := rfl
  dsimp only [porPerfil]
  simp_rw [hf]
  rw [abreProd P
    (fun p i => fija ((P p).peso i) * selecciona t p (leePuerto L D pos lam mu p i)),
    mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he (p : ↥D.primeros) : (original L D pos lam mu b a).cadena p =
      leePuerto L D pos lam mu p (a p) := by
    change (if h : p.val ∈ D.primeros then leePuerto L D pos lam mu p.val (a ⟨p.val,h⟩)
      else elemental) = _
    rw [dif_pos p.property]
  have h := separa (orden L D pos b) t hv (original L D pos lam mu b a) rfl
  simp_rw [he] at h
  rw [mul_left_comm,h,prod_mul_distrib,← map_prod,mul_left_comm]
  rfl

end ConPuertos

section Empalme
variable {T : Tablero} {X : Campos T} (L : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H) (E : MatPaq)
    (N : ℕ) (i j : ↥(enlaces D) → S)

def pesoPar (T : Tablero) (d : Diagrama) (y : Fin d.q → Fin T.n × Fin T.n)
    (l : Fin d.m → ℤ) (m : ℤ) (v : Puerto) : ℂ :=
  if d.tipo v = .campo then signo v.esNudo (d.par v).esNudo else d.entrada T y l m v

def prefactor (T : Tablero) (d : Diagrama) (y : Fin d.q → Fin T.n × Fin T.n)
    (l : Fin d.m → ℤ) (m : ℤ) := ∏ v ∈ d.primeros, pesoPar T d y l m v

def Coincide : Prop :=
  ∀ t (a b : S), tablaCampo L t a b = dos (tabla S β δ E N t a b)

def Asignados : Prop :=
  ∀ v : ↥(enlaces D), (i v).val = D.lineaP T pos lam mu v ∧
    (j v).val = D.lineaP T pos lam mu (D.par v)

variable (hs : Simetrico β δ E) (hc : Coincide L S β δ E N)
    (hi : Asignados (T:=T) D pos lam mu S i j)

include hs hc hi in
theorem productoFactores (t : ↥(enlaces D) → Perfil) :
    (∏ p : ↥D.primeros, factor L D pos lam mu t p) =
    fija (prefactor T D pos lam mu) *
      ∏ p : ↥(enlaces D), dos (tabla S β δ E N (t p) (i p) (j p)) := by
  let f := fun v : Puerto => if h : v ∈ enlaces D then
    dos (tabla S β δ E N (t ⟨v,h⟩) (i ⟨v,h⟩) (j ⟨v,h⟩)) else 1
  have e (v : Puerto) (hv : v ∈ D.primeros) :
      factor L D pos lam mu t v = fija (pesoPar T D pos lam mu v) * f v := by
    rw [factor,orienta,pesoPar]
    by_cases hk : D.tipo v = .campo
    · have he : v ∈ enlaces D :=
        mem_filter.mpr ⟨(mem_filter.mp hv).1,hk,(mem_filter.mp hv).2⟩
      let u : ↥(enlaces D) := ⟨v,he⟩
      obtain ⟨ha,hb⟩ := hi u
      simp only [u] at ha hb
      simp only [hk,if_true,f,bit,dif_pos he,← ha,← hb]
      split
      · rw [hc,simetrica S β δ E N hs]
      · rw [hc]
    have he : v ∉ enlaces D := fun h => hk (mem_filter.mp h).2.1
    simp [hk,f,he]
  have h : enlaces D ⊆ D.primeros := fun _ hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have h0 (v : Puerto) (_ : v ∈ D.primeros) (hn : v ∉ enlaces D) : f v = 1 := by
    simp [f,hn]
  rw [univ_eq_attach,prod_attach D.primeros (factor L D pos lam mu t),
    prod_congr rfl e,prod_mul_distrib,prefactor,map_prod,← prod_subset h h0,
    ← prod_attach (enlaces D) f,← univ_eq_attach]
  apply congrArg (_ * ·)
  exact prod_congr rfl fun p _ => by simp only [f,dif_pos p.property]

include hs hc hi in
theorem empalmaPerfil (hv : D.Valido) (b : (sitios (X:=X) D pos).indice)
    (t : ↥(enlaces D) → Perfil) :
    porPerfil L D pos lam mu b t = fija (prefactor T D pos lam mu) *
      dos (pesos S β δ E N (molde (orden L D pos b) t) i j) := by
  let z := molde (orden L D pos b) t
  have h := abrePerfil L D pos lam mu b t hv
  have he := desplaza S β δ E N z i j hv
  unfold conjunto cuentaConjunto at he
  rw [porPaquetes] at he
  change u^(libres z).card * dos (pesos S β δ E N z i j) =
      letra (inserciones z) (marcaIdentidad z).card *
      ∏ p : ↥(enlaces D), dos (tabla S β δ E N (perfiles z p) (i p) (j p)) at he
  rw [show perfiles z = t from perfilMolde _ _] at he
  dsimp only at h
  rw [productoFactores L D pos lam mu S β δ E N i j hs hc hi,mul_left_comm _ (fija _),← he,
    mul_left_comm (fija _)] at h
  apply extDos
  intro a g
  rw [← sube _ a g (libres z).card,h,sube]

def puertosLeidos (b : (sitios (X:=X) D pos).indice) :=
  porGrados (puertos (X:=X) D pos lam mu) (fun a =>
    grados (fichasRed L) D ⟨pos,lam,mu,b,a⟩)

theorem sumaPerfiles (b : (sitios (X:=X) D pos).indice) :
    dos (puertosLeidos L D pos lam mu b) =
      ∑ t : ↥(enlaces D) → Perfil, porPerfil L D pos lam mu b t := by
  rw [puertosLeidos,polinomio]
  simp only [porPerfil]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [← mul_sum,sum_ite_eq,mem_univ,if_true]
  rfl

include hs hc hi in
/-- Identidades y signos quedan fuera de la suma de enlaces. Se mantienen
las multiplicidades de las aperturas y los grados auxiliares reales. -/
theorem empalma (hv : D.Valido) (b : (sitios (X:=X) D pos).indice) (a g : ℕ) :
    puertosLeidos L D pos lam mu b a g = prefactor T D pos lam mu *
      lecturaTotal S β δ E N (orden L D pos b) i j a g := by
  rw [← leeDos (puertosLeidos L D pos lam mu b) a g,sumaPerfiles,leeFin,sumaPartes,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [empalmaPerfil L D pos lam mu S β δ E N i j hs hc hi hv,leeFija,leeDos]

end Empalme

section Asignacion
variable {T : Tablero} {X : Campos T} (L : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H) (E : MatPaq)
    (N : ℕ) (i j : ↥(enlaces D) → S)

def nudos (T : Tablero) (d : Diagrama) : ℂ :=
  (((∏ κ : Fin d.m, pesoNudo (d.puertos κ)) * d.pesoMarca T : ℝ) : ℂ)

def valorTermino := porGrados (terminoAbierto X D pos lam mu) (fun y =>
  grados (fichasRed L) D ⟨pos,lam,mu,y⟩)

theorem termino (a g : ℕ) :
    valorTermino L D pos lam mu a g =
    nudos T D * ∑ b ∈ (sitios (X:=X) D pos).claves,
      (sitios (X:=X) D pos).peso b * puertosLeidos L D pos lam mu b a g := by
  unfold valorTermino puertosLeidos
  simp only [porGrados,terminoAbierto,escalaPaq,cruzaPaq,sitios,puertos,nudos,
    sum_filter,sum_product,mul_sum,mul_ite,mul_zero]

def polSitios : Dos :=
  ∏ k : Fin D.q, ∑ b ∈ (X.sitio (D.dirs k) (pos k).1 (pos k).2).claves,
    fija ((X.sitio (D.dirs k) (pos k).1 (pos k).2).peso b) *
      (PowerSeries.X:Dos)^(L.sitio (D.dirs k) (pos k).1 (pos k).2 b + 1)

theorem juntaSitios (t : ↥(enlaces D) → Perfil) :
    polSitios L D pos =
      ∑ b ∈ (sitios (X:=X) D pos).claves, fija ((sitios (X:=X) D pos).peso b) *
        (PowerSeries.X:Dos)^(inserciones (molde (orden L D pos b) t)) := by
  unfold polSitios
  rw [abreProd (fun k : Fin D.q => X.sitio (D.dirs k) (pos k).1 (pos k).2)]
  refine sum_congr rfl fun b _ => ?_
  simp only [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum]
  rfl

theorem mismo (hv : D.Valido) (o : Fin D.q → ℕ) (t : ↥(enlaces D) → Perfil) :
    libres (molde o t) = libres (molde 0 t) ∧
    marcaIdentidad (molde o t) = marcaIdentidad (molde 0 t) :=
  correcciones hv _ _ fun _ _ => rfl

variable (hs : Simetrico β δ E) (hc : Coincide L S β δ E N)
    (hi : Asignados (T:=T) D pos lam mu S i j)

include hs hc hi in
/-- Empalme de término completo. Las identidades, los signos, el factor
de nudos y la marca se extraen antes de leer los enlaces de campo. -/
theorem terminoEnlaces (hv : D.Valido) (a g : ℕ) :
    valorTermino L D pos lam mu a g =
    (nudos T D * prefactor T D pos lam mu) *
      ∑ b ∈ (sitios (X:=X) D pos).claves, (sitios (X:=X) D pos).peso b *
        lecturaTotal S β δ E N (orden L D pos b) i j a g := by
  rw [termino,mul_assoc]
  apply congrArg (nudos T D * ·)
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [empalma L D pos lam mu S β δ E N i j hs hc hi hv,mul_left_comm]

end Asignacion

section Fisica
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open ReinasInserta
open ReinasMascara (cuatro)
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

def indice := Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n U) L)
  (columnasGram (columna n) (viva L Y.x))

theorem simetria : Simetrico (tramosTorres (soporte n R) (soporte n C) s)
    (indice Y) (eTorres (soporte n R) (soporte n C) s) := by
  have ht := simetriaTorres (separadas n Y.H.separa) s
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [show eTorres (soporte n R) (soporte n C) s i j =
      eTorres (soporte n R) (soporte n C) s j i from congrArg (fun a : ℝ => atomoPaq a) (ht i j)]
  · intro f i j
    by_cases h : i = j
    · subst j
      rfl
    simp only [tramo,tramosTorres,pTorres,unePaq,sum_sigma,eTorres]
    refine sum_congr rfl fun x _ => ?_
    have hp : (if x = 0 then atomoPaq (if i = j then 1 else 0) else
        escalaPaq (-1) (atomoPaq (dTorres (soporte n R) (soporte n C) s i j))) =
        (if x = 0 then atomoPaq (if j = i then 1 else 0) else
        escalaPaq (-1) (atomoPaq (dTorres (soporte n R) (soporte n C) s j i))) := by
      rw [if_neg h,if_neg (Ne.symm h),ht]
    exact congrArg (fun P : Paquete => ∑ a ∈ P.claves,
      fija (P.peso a) * u^(decide (x ≠ 0)).toNat * f (decide (x ≠ 0))) hp
  · intro i j
    have he : columnasGram (columna n) (viva L Y.x) i j =
        columnasGram (columna n) (viva L Y.x) j i := by
      funext k z
      by_cases h : i = j
      · subst j
        rfl
      simp only [columnasGram,if_neg h,if_neg (Ne.symm h)]
      ring
    simp only [ReinasCierreDos.Productos.sitio,indice,Cadenas.indiceH,hPaq,jetsPaq,he]

theorem coincide : Coincide (Balance.motor Y).etiquetas (soporte n L)
    (tramosTorres (soporte n R) (soporte n C) s) (indice Y)
    (eTorres (soporte n R) (soporte n C) s) (ordenInsercion J n) := by
  intro t i j
  exact campoFisico (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (indice Y) (eTorres (soporte n R) (soporte n C) s) (ordenInsercion J n)
    (tablero n s L) K
    (fun F x y => jetsPaq (2*r) (ordenInsercion J n) univ
      (ReinasMetas.Exterior.sitio (catalogo n U) L (viva L Y.x) F x y))
    (fun _ _ _ q => q.1) t i j

variable (D : Diagrama) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ)

def Vivas (U L : Finset ℕ) : Prop :=
  ∀ k : Fin D.q, cuatro (pos k).1 (pos k).2 ∈ fibrasFila (catalogo n U) L

def nudosEn (T : Tablero) (d : Diagrama) :=
  Fintype.piFinset (fun k : Fin d.m => T.lineas (d.fam k))

theorem soportePuerto (hp : Vivas D pos U L) (hl : lam ∈ nudosEn (Balance.motor Y).T D)
    (hm : mu ∈ D.lineasMarca (Balance.motor Y).T) (v : Puerto) (hv : v ∈ D.Puertos) :
    D.lineaP (Balance.motor Y).T pos lam mu v ∈ soporte n L := by
  cases v with
  | sitio i F =>
    have hi := ((sitio_mem _ _ _).mp hv).1
    rw [Diagrama.lineaP,dif_pos hi]
    exact ReinasFisica.Ordinarios.vive Y (u:=pos ⟨i,hi⟩) (hp ⟨i,hi⟩) F
  | nudo k t =>
    have hk := ((nudo_mem _ _ _).mp hv).1
    rw [Diagrama.lineaP,dif_pos hk]
    exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.fam k,lam ⟨k,hk⟩)).mp
      (Fintype.mem_piFinset.mp hl ⟨k,hk⟩)
  | marca =>
    obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp ((marca_mem D).mp hv)
    simp only [Diagrama.lineasMarca,hF] at hm
    simp only [Diagrama.lineaP,hF]
    exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (F,mu)).mp hm

theorem fuera (hp : ¬ Vivas D pos U L) (a g : ℕ) :
    valorTermino (Balance.motor Y).etiquetas D pos lam mu a g = 0 := by
  rw [termino]
  obtain ⟨k,hk⟩ := not_forall.mp hp
  refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ => mul_eq_zero_of_left ?_ _)
  unfold sitios
  change (∏ l : Fin D.q, ((Balance.motor Y).X.sitio (D.dirs l) (pos l).1 (pos l).2).peso (z l)) = 0
  refine prod_eq_zero (mem_univ k) ?_
  change escalon (2*r) (ReinasMetas.Exterior.sitio (catalogo n U) L (viva L Y.x)
    (D.dirs k) (pos k).1 (pos k).2 (z k).2) (z k).1 = 0
  rw [ReinasMetas.Exterior.sitio,if_neg hk,escalon,jetConstante,mul_zero]

end Fisica

section Contraccion
variable {T : Tablero} {X : Campos T} (L : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H) (E : MatPaq)
    (N : ℕ) (i j : ↥(enlaces D) → S)

/-- La suma geométrica termina en la misma longitud que el paquete.
Cada potencia conserva ambos índices auxiliares de sus tramos. -/
def matrizFinita (t : Perfil) (x y : S) :=
  directa (punta t.1) (punta t.2) E x y +
    (matriz S (tramo β (punta t.1)) * matriz S (sitio δ) *
      (∑ l ∈ range N, giro S β δ ^ l) * matriz S (tramo β (punta t.2))) x y

theorem finita (t : Perfil) (x y : S) :
    dos (tabla S β δ E N t x y) = matrizFinita S β δ E N t x y := by
  have h := congrFun (congrFun (abiertas S β δ (punta t.1) (punta t.2) E N) x) y
  rw [Matrix.sub_apply] at h
  rw [leePerfil,matrizFinita,← h]
  rw [add_comm]
  exact (sub_add_cancel _ _).symm

/-- Las potencias de los sitios se suman primero. Los dos desplazamientos
del grado de campo dependen sólo del perfil de extremos y del diagrama. -/
def contraccion (Q : Perfil → S → S → Dos) (a g : ℕ) :=
  (nudos T D * prefactor T D pos lam mu) *
    ∑ t : ↥(enlaces D) → Perfil,
      let z := molde (D:=D) 0 t
      lee ((polSitios L D pos * u^(marcaIdentidad z).card) *
        ∏ p : ↥(enlaces D), Q (t p) (i p) (j p)) a (g+(libres z).card)

variable (hs : Simetrico β δ E) (hc : Coincide L S β δ E N)
    (hi : Asignados (T:=T) D pos lam mu S i j)

include hs hc hi in
theorem descompone (hv : D.Valido) :
    dos (valorTermino L D pos lam mu) =
      fija (nudos T D * prefactor T D pos lam mu) *
      ∑ t : ↥(enlaces D) → Perfil, ∑ b ∈ (sitios (X:=X) D pos).claves,
        fija ((sitios (X:=X) D pos).peso b) *
        dos (pesos S β δ E N (molde (orden L D pos b) t) i j) := by
  apply extDos
  intro a g
  rw [leeDos,terminoEnlaces L D pos lam mu S β δ E N i j hs hc hi hv,leeFija,sum_comm]
  simp only [leeFin,leeFija,leeDos,sumaPartes,mul_sum]

include hs hc hi in
theorem contrae (hv : D.Valido) (W : Dos) (Q : Perfil → S → S → Dos) (a g : ℕ)
    (he : ∀ z : Ficha D, lee (W * dos (pesos S β δ E N z i j)) a g =
      lee (letra (inserciones z) (marcaIdentidad z).card *
        ∏ p : ↥(enlaces D), Q (perfiles z p) (i p) (j p)) a (g+(libres z).card)) :
    lee (W * dos (valorTermino L D pos lam mu)) a g =
      contraccion L D pos lam mu S i j Q a g := by
  rw [descompone L D pos lam mu S β δ E N i j hs hc hi hv,mul_left_comm,leeFija,
    mul_sum,leeFin,contraccion]
  apply congrArg (nudos T D * prefactor T D pos lam mu * ·)
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  rw [juntaSitios L D pos t,mul_sum,leeFin,sum_mul,sum_mul,leeFin]
  refine sum_congr rfl fun b _ => ?_
  obtain ⟨hl,hm⟩ := mismo D hv (orden L D pos b) t
  rw [mul_left_comm,leeFija,he,hl,hm,perfilMolde,letra]
  simp only [mul_assoc,leeFija]

include hs hc hi in
theorem contraeFinita (hv : D.Valido) (a g : ℕ) :
    valorTermino L D pos lam mu a g =
      contraccion L D pos lam mu S i j (matrizFinita S β δ E N) a g := by
  rw [← leeDos (valorTermino L D pos lam mu) a g,← one_mul (dos _)]
  refine contrae L D pos lam mu S β δ E N i j hs hc hi hv 1 _ a g fun z => ?_
  have h := desplaza S β δ E N z i j hv
  unfold conjunto cuentaConjunto at h
  rw [porPaquetes] at h
  change u^(libres z).card * dos (pesos S β δ E N z i j) =
      letra (inserciones z) (marcaIdentidad z).card *
      ∏ p : ↥(enlaces D), dos (tabla S β δ E N (perfiles z p) (i p) (j p)) at h
  simp_rw [finita] at h
  rw [one_mul,← h,sube]

include hs hc hi in
theorem contraeDet (hv : D.Valido) (a g : ℕ) (ha : a ≤ N) :
    lee ((1-giro S β δ).det^D.k * dos (valorTermino L D pos lam mu)) a g =
      contraccion L D pos lam mu S i j (numerador S β δ E) a g := by
  refine contrae L D pos lam mu S β δ E N i j hs hc hi hv _ _ a g fun z => ?_
  have h := productoFicha S β δ E N z i j hv (g+(libres z).card)
    a (Nat.lt_succ_of_le ha) (g+(libres z).card) le_rfl
  rw [mul_left_comm,sube] at h
  exact h

end Contraccion

section Inventario
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open ReinasInserta
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)
    (D : Diagrama) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ)

def Admitida : Prop :=
  let x := D.lineaP (Balance.motor Y).T pos lam mu
  ∀ v : ↥(enlaces D), x v ∈ soporte n L ∧ x (D.par v) ∈ soporte n L

def izq (h : Admitida Y D pos lam mu) (v : ↥(enlaces D)) : ↥(soporte n L) :=
  ⟨_,(h v).1⟩

def der (h : Admitida Y D pos lam mu) (v : ↥(enlaces D)) : ↥(soporte n L) :=
  ⟨_,(h v).2⟩

theorem pone (h : Admitida Y D pos lam mu) :
    Asignados (T:=(Balance.motor Y).T) D pos lam mu (soporte n L)
      (izq Y D pos lam mu h) (der Y D pos lam mu h) := fun _ => ⟨rfl,rfl⟩

theorem coloca (hv : D.Valido) (hp : Vivas D pos U L) (hl : lam ∈ nudosEn (Balance.motor Y).T D)
    (hm : mu ∈ D.lineasMarca (Balance.motor Y).T) : Admitida Y D pos lam mu := by
  intro v
  have h := (mem_filter.mp v.property).1
  exact ⟨soportePuerto Y D pos lam mu hp hl hm _ h,
    soportePuerto Y D pos lam mu hp hl hm _ (v_par hv h).1⟩

def matrizRama := matrizFinita (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (indice Y) (eTorres (soporte n R) (soporte n C) s) (ordenInsercion J n)
def adjuntaRama := numerador (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (indice Y) (eTorres (soporte n R) (soporte n C) s)

def aporte (Q : Perfil → ↥(soporte n L) → ↥(soporte n L) → Dos) (a g : ℕ) :=
  if h : Admitida Y D pos lam mu then
    contraccion (Balance.motor Y).etiquetas D pos lam mu (soporte n L)
      (izq Y D pos lam mu h) (der Y D pos lam mu h) Q a g
  else 0

def simetriaRed (d : Diagrama) : ℂ :=
  ((1 / ((d.q.factorial : ℝ)*d.m.factorial) : ℝ) : ℂ)

def inventario (Q : Perfil → ↥(soporte n L) → ↥(soporte n L) → Dos) (a g : ℕ) :=
  let T := (Balance.motor Y).T
  simetriaRed D * ∑ y : Fin D.q → Fin n × Fin n,
    ∑ l ∈ nudosEn T D, ∑ m ∈ D.lineasMarca T, aporte Y D y l m Q a g

theorem pesoRed {T : Tablero} {X : Campos T} (L' : Etiquetas X) (d : Diagrama) (a g : ℕ) :
    porGrados (redAbierta X d) (grados (fichasRed L') d) a g =
    simetriaRed d * ∑ y : Fin d.q → Fin T.n × Fin T.n,
      ∑ l ∈ nudosEn T d, ∑ m ∈ d.lineasMarca T, valorTermino L' d y l m a g := by
  simp only [valorTermino,porGrados,redAbierta,escalaPaq,unePaq,nudosEn,simetriaRed,
    sum_filter,sum_sigma,mul_sum,mul_ite,mul_zero]

theorem serieRed {T : Tablero} {X : Campos T} (L' : Etiquetas X) (d : Diagrama) :
    dos (porGrados (redAbierta X d) (grados (fichasRed L') d)) =
    fija (simetriaRed d) * ∑ y : Fin d.q → Fin T.n × Fin T.n,
      ∑ l ∈ nudosEn T d, ∑ m ∈ d.lineasMarca T, dos (valorTermino L' d y l m) := by
  apply extDos
  intro a g
  simp only [leeDos,pesoRed,leeFija,leeFin]

variable (Q : Perfil → ↥(soporte n L) → ↥(soporte n L) → Dos)

theorem juntaRed (hv : D.Valido) (W : Dos) (a g : ℕ)
    (he : ∀ (y : Fin D.q → Fin n × Fin n) (l : Fin D.m → ℤ) (m : ℤ)
        (h : Admitida Y D y l m),
      lee (W * dos (valorTermino (Balance.motor Y).etiquetas D y l m)) a g =
      contraccion (Balance.motor Y).etiquetas D y l m (soporte n L)
        (izq Y D y l m h) (der Y D y l m h) Q a g) :
    let M := Balance.motor Y
    lee (W * dos (porGrados (redAbierta M.X D) (ordenes M D))) a g =
    inventario Y D Q a g := by
  dsimp only [ordenes]
  rw [serieRed,mul_left_comm,leeFija]
  rw [inventario]
  apply congrArg (_ * ·)
  simp only [mul_sum,leeFin]
  refine sum_congr rfl fun y _ => sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
  unfold aporte
  by_cases h : Admitida Y D y l m
  · rw [dif_pos h,he y l m h]
  rw [dif_neg h]
  have hz : ¬ Vivas D y U L := fun hp => h (coloca Y D y l m hv hp hl hm)
  have hu : dos (valorTermino (Balance.motor Y).etiquetas D y l m) = 0 := by
    apply extDos
    intro i j
    rw [leeDos,leeCero,fuera Y D y l m hz]
  rw [hu,mul_zero,leeCero]

/-- Ambas etiquetas exteriores y todas las posiciones. El polinomio
matricial coincide en todos los grados, incluso por encima del corte. -/
theorem redFinita (hv : D.Valido) (a g : ℕ) :
    let M := Balance.motor Y
    porGrados (redAbierta M.X D) (ordenes M D) a g = inventario Y D (matrizRama Y) a g := by
  have h := juntaRed Y D (matrizRama Y) hv 1 a g fun y l m h => by
    rw [one_mul,leeDos]
    exact contraeFinita (Balance.motor Y).etiquetas D y l m (soporte n L) _ _ _ _ _ _
      (simetria Y) (coincide Y) (pone Y D y l m h) hv a g
  simpa only [one_mul,leeDos] using h

/-- En los grados físicos también se puede usar la adjunta. El exponente
del determinante es el número de enlaces comprimidos del diagrama. -/
theorem redDet (hv : D.Valido) (a g : ℕ) (ha : a ≤ ordenInsercion J n) :
    let M := Balance.motor Y
    lee ((1-bucle Y).det^D.k * dos (porGrados (redAbierta M.X D) (ordenes M D))) a g =
      inventario Y D (adjuntaRama Y) a g := by
  exact juntaRed Y D (adjuntaRama Y) hv _ a g fun y l m h =>
    contraeDet (Balance.motor Y).etiquetas D y l m (soporte n L) _ _ _ _ _ _
      (simetria Y) (coincide Y) (pone Y D y l m h) hv a g ha

end Inventario

section Sectores
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open ReinasInserta ReinasOperador ReinasUnion
open ReinasEnlace.General (fondo sello)
open ReinasCierreDos.Borde (bajoU bajoV ordinarioBajo marcadoBajo)
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

def sector (A : Finset Diagrama) (a g : ℕ) :=
  ∑ d ∈ A, inventario Y d (matrizRama Y) a g

theorem agrega (A : Finset Diagrama) (hA : ∀ d ∈ A, d.Valido) (a g : ℕ) :
    let M := Balance.motor Y
    redes M.X (ordenes M) A a g = sector Y A a g :=
  sum_congr rfl fun d hd => redFinita Y d (hA d hd) a g

def ordinarias (a g : ℕ) : ℂ :=
  let M := Balance.motor Y
  if a = 0 then 0 else
  if a = 1 ∧ g = 1 then
    2*fondo Y 2 1 - 2*fondo Y 2 0*fondo Y 0 1 - 2*((s:ℂ)*M.ciclos 2 1)
  else ((a:ℂ)+1) * ((s:ℂ)^g * ∑ j ∈ range (a+1+3*g+1),
    sector Y (sumasFinitas j M.T).1.choose (a+1) g)

def marcadas (a g : ℕ) : ℂ :=
  let M := Balance.motor Y
  if g = 0 ∨ a = 1 then 0 else
  if a = 0 ∧ g = 1 then sello Y 0 1 else
  if a = 2 ∧ g = 1 then sello Y 2 1 - sello Y 0 1*fondo Y 2 0
  else (s:ℂ)^g * ∑ j ∈ range (a+3*g), sector Y (sumasFinitas (j+1) M.T).2.choose a g

theorem sectorU : vertices Y = ordinarias Y := by
  have h (j : ℕ) := agrega Y (sumasFinitas j (Balance.motor Y).T).1.choose
    (fun d hd => (((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 d).mp hd).1)
  funext a g
  simp only [vertices,ordinarias,h]

theorem sectorV : Identidad.conMarcaU Y = marcadas Y := by
  have h (j : ℕ) := agrega Y (sumasFinitas j (Balance.motor Y).T).2.choose
    (fun d hd => (((sumasFinitas j (Balance.motor Y).T).2.choose_spec.1 d).mp hd).1)
  funext a g
  simp only [Identidad.conMarcaU,marcadas,Identidad.marcada,serieV,leeDilata,
    ReinasUnica.pos,leeFin,leeDos,conMarca,h]

theorem fronteraU (a g : ℕ) (ha : a < ordenInsercion J n) (hb : bajoU a g) :
    lee (2 * dos (vertices Y) * fondoDos Y) a g = lee (dz (fondoDos Y)) a g := by
  have hf : lee (dos (fondo Y)) 0 0 = 1 := (leeDos _ _ _).trans (Identidad.unidad Y)
  have ht : Cerca (a+1) g (dz (det Y) + det Y*(2*dz (ciclo Y))) 0 :=
    fun i hi j hj => ciclos Y g i (by omega) j hj
  have he : Cerca (a+1) g (dos (Identidad.libre Y)*dos (fondo Y)) (dz (dos (fondo Y))) := by
    intro i hi j hj
    rw [lectura,leeD,leeDos]
    exact ordinarioBajo Y i j (by omega) (by unfold bajoU at hb ⊢; omega)
  rw [← ReinasCierreDos.Productos.separacion]
  exact ((izquierdo hf (constante Y) ht).mp he) a (by omega) g le_rfl

theorem sinUno (ha : 0 < ordenInsercion J n) (g : ℕ) :
    lee (det Y * dos (fondo Y)) 1 g = 0 := by
  have hd (k : ℕ) : lee (det Y) 1 k = 0 := by
    have h := leyCiclos Y 0 ha k
    simpa [prodZ,estrella,ReinasCierreDos.Productos.entrada] using h.symm
  have hf (k : ℕ) : fondo Y 1 k = 0 := by
    have h := ordinarioBajo Y 0 k ha (Or.inl rfl)
    simpa [prodZ,estrella,Identidad.libre] using h.symm
  rw [porSerie]
  simp [prodZ,sum_range_succ,estrella,leeDos,hd,hf]

/-- El conjunto de grados ya probados con marca tiene una fila no
hereditaria. Al pasar al determinante el único término adicional posible
en ella se anula por el coeficiente lineal de D F. -/
theorem fronteraV (a g : ℕ) (ha : a ≤ ordenInsercion J n) (hb : bajoV a g) :
    lee (dos (Identidad.conMarcaU Y) * fondoDos Y) a g = lee (selloDos Y) a g := by
  let Z := det Y * dos (fondo Y)
  rw [fondoDos,selloDos,show dos (Identidad.conMarcaU Y) * (det Y * dos (fondo Y)^2) =
      dos (Identidad.conMarcaU Y) * dos (fondo Y) * Z by unfold Z; ring,
    mul_comm (det Y * dos (fondo Y)) (dos (sello Y)),porSerie,porSerie]
  unfold prodZ estrella
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hl := mem_range.mp hi
  have hk := mem_range.mp hj
  by_cases h : a = 1 ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := h
    have he : lee Z (1-0) (g-j) = 0 := sinUno Y ha _
    change _ * lee Z (1-0) (g-j) = _ * lee Z (1-0) (g-j)
    rw [he,mul_zero,mul_zero]
  rw [lectura,leeDos,marcadoBajo Y i j (by unfold bajoV at hb ⊢; omega)]

/-- Sólo quedan las comparaciones con las componentes distinguidas de las
inserciones. En el primer miembro ya se sumaron ciclos, orientaciones,
aperturas, posiciones y etiquetas, con los factores de simetría. -/
def Interior : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g →
    lee (2 * dos (ordinarias Y) * fondoDos Y) a g = lee (dz (fondoDos Y)) a g) ∧
  (∀ a ≤ N, ∀ g ≤ G, ¬ bajoV a g →
    lee (dos (marcadas Y) * fondoDos Y) a g = lee (selloDos Y) a g)

theorem redes : Redes Y ↔ Interior Y := by
  rw [Interior,← sectorU,← sectorV,Redes]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun a ha g hg _ => h a ha g hg,fun a ha g hg _ => k a (by omega) g hg⟩
  rintro ⟨h,k⟩
  constructor
  · intro a ha g hg
    by_cases hb : bajoU a g
    · exact fronteraU Y a g ha hb
    exact h a ha g hg hb
  · intro a ha g hg
    by_cases hb : bajoV a g
    · exact fronteraV Y a g (by omega) hb
    exact k a (by omega) g hg hb

theorem rama : ReinasUnion.Fila.rama Y ↔ Interior Y :=
  (ReinasCierreDos.rama Y).trans (redes Y)

end Sectores

section Identidades
variable (T : Tablero) (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ)

def Coinciden : Prop :=
  ∀ p ∈ D.primeros, D.tipo p = .identidad →
    D.lineaP T pos lam mu p = D.lineaP T pos lam mu (D.par p)

def signoRed (d : Diagrama) := ∏ p ∈ d.primeros, ReinasFisica.Ordinarios.signo d p

theorem porPuerto (p : Puerto) :
    pesoPar T D pos lam mu p =
      if D.tipo p = .identidad →
          D.lineaP T pos lam mu p = D.lineaP T pos lam mu (D.par p)
      then ReinasFisica.Ordinarios.signo D p else 0 := by
  by_cases h : D.lineaP T pos lam mu p = D.lineaP T pos lam mu (D.par p) <;>
    cases ht : D.tipo p <;> cases ha : p.esNudo <;> cases hb : (D.par p).esNudo <;>
      simp [pesoPar,ReinasFisica.Ordinarios.signo,Diagrama.entrada,ReinasCoste.delta,
        signo,h,ht,ha,hb]

theorem deltaRed :
    prefactor T D pos lam mu =
      if Coinciden T D pos lam mu then signoRed D else 0 := by
  by_cases h : Coinciden T D pos lam mu
  · rw [if_pos h]
    exact prod_congr rfl fun p hp => (porPuerto T D pos lam mu p).trans (if_pos (h p hp))
  rw [if_neg h]
  unfold Coinciden at h
  obtain ⟨p,hp⟩ := not_forall.mp h
  obtain ⟨hp,hi⟩ := not_forall.mp hp
  exact prod_eq_zero hp ((porPuerto T D pos lam mu p).trans (if_neg hi))

end Identidades

section Filtra
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasInserta
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)
    (D : Diagrama) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (Q : Perfil → ↥(soporte n L) → ↥(soporte n L) → Dos)

def lecturaAsignada (a g : ℕ) : ℂ :=
  if h : Admitida Y D pos lam mu then
    ∑ t : ↥(enlaces D) → Perfil,
      let z := molde (D:=D) 0 t
      lee ((polSitios (Balance.motor Y).etiquetas D pos * u^(marcaIdentidad z).card) *
        ∏ v : ↥(enlaces D), Q (t v) (izq Y D pos lam mu h v) (der Y D pos lam mu h v))
        a (g+(libres z).card)
  else 0

theorem extraeSigno (a g : ℕ) :
    let T := (Balance.motor Y).T
    aporte Y D pos lam mu Q a g =
      nudos T D * signoRed D *
      (if Coinciden T D pos lam mu then lecturaAsignada Y D pos lam mu Q a g else 0) := by
  dsimp only
  unfold aporte lecturaAsignada
  by_cases h : Admitida Y D pos lam mu
  · rw [dif_pos h,dif_pos h,contraccion,deltaRed]
    by_cases hc : Coinciden (Balance.motor Y).T D pos lam mu <;> simp [hc]
  simp [h]

def pesoDiagrama := simetriaRed D * (nudos (Balance.motor Y).T D * signoRed D)

/-- Las identidades actúan como restricciones de igualdad sobre las
asignaciones. Sale un único signo por diagrama, independiente de los
sitios, las etiquetas de línea y las aperturas de campo. -/
theorem filtra (a g : ℕ) :
    let T := (Balance.motor Y).T
    inventario Y D Q a g =
      pesoDiagrama Y D * ∑ y : Fin D.q → Fin n × Fin n,
        ∑ l ∈ nudosEn T D, ∑ m ∈ D.lineasMarca T with Coinciden T D y l m,
          lecturaAsignada Y D y l m Q a g := by
  simp only [inventario,pesoDiagrama,extraeSigno,sum_filter,mul_sum,mul_assoc]

theorem sitioFisico :
    polSitios (Balance.motor Y).etiquetas D pos =
      ∏ k : Fin D.q, ∑ a ∈ range (ordenInsercion J n),
        fija (escalon (2*r) (ReinasMetas.Exterior.sitio (catalogo n U) L
          (viva L Y.x) (D.dirs k) (pos k).1 (pos k).2 ()) a) * (PowerSeries.X:Dos)^(a+1) := by
  unfold polSitios
  refine prod_congr rfl fun k _ => ?_
  let f := ReinasMetas.Exterior.sitio (catalogo n U) L
          (viva L Y.x) (D.dirs k) (pos k).1 (pos k).2
  change (∑ x ∈ (range (ordenInsercion J n)) ×ˢ (univ : Finset Unit),
      fija (escalon (2*r) (f x.2) x.1) * (PowerSeries.X:Dos)^(x.1+1)) = _
  rw [sum_product]
  simp [f]

theorem fueraPol (hp : ¬ Vivas D pos U L) :
    polSitios (Balance.motor Y).etiquetas D pos = 0 := by
  rw [sitioFisico]
  obtain ⟨k,hk⟩ := not_forall.mp hp
  refine prod_eq_zero (mem_univ k) (sum_eq_zero fun a _ => ?_)
  rw [ReinasMetas.Exterior.sitio,if_neg hk,escalon,jetConstante,mul_zero,map_zero,zero_mul]

theorem fueraLectura (hp : ¬ Vivas D pos U L) (a g : ℕ) :
    lecturaAsignada Y D pos lam mu Q a g = 0 := by
  simp [lecturaAsignada,fueraPol Y D pos hp,leeCero]

theorem filtraViva (a g : ℕ) :
    let T := (Balance.motor Y).T
    inventario Y D Q a g =
      pesoDiagrama Y D * ∑ y : Fin D.q → Fin n × Fin n with Vivas D y U L,
        ∑ l ∈ nudosEn T D, ∑ m ∈ D.lineasMarca T with Coinciden T D y l m,
          lecturaAsignada Y D y l m Q a g := by
  dsimp only
  rw [filtra]
  apply congrArg (pesoDiagrama Y D * ·)
  symm
  refine sum_subset (filter_subset _ _) fun y hy hn =>
    sum_eq_zero fun l _ => sum_eq_zero fun m _ => ?_
  exact fueraLectura Y D y l m Q (fun hp => hn (mem_filter.mpr ⟨hy,hp⟩)) a g

end Filtra

section Nucleo

def campoT (R C : Finset Linea) (s : ℝ) (i j : Linea) : Dos :=
  fija (dTorres R C s i j) * u

def identidadT (i j : Linea) : Dos := if i = j then 1 else 0

theorem extremoT (R C : Finset Linea) (s : ℝ) (p : Bool → Dos) (i j : Linea) :
    tramo (tramosTorres R C s) p i j =
      identidadT i j * p false - campoT R C s i j * p true := by
  simp only [tramo,tramosTorres,pTorres,unePaq,sum_sigma,sum_range_succ,sum_range_zero,zero_add]
  change (∑ _a ∈ ({()} : Finset Unit), fija (if i = j then 1 else 0) * u^0 * p false) +
    (∑ _a ∈ ({()} : Finset Unit), fija ((-1:ℂ) * dTorres R C s i j) * u^1 * p true) = _
  by_cases h : i = j <;> simp [h,identidadT,campoT,sub_eq_add_neg]

theorem tipoT (R C : Finset Linea) (s : ℝ) (t : Bool) (i j : Linea) :
    tramo (tramosTorres R C s) (punta t) i j =
      if t then -campoT R C s i j else identidadT i j := by
  cases t <;> simp [extremoT,punta]

theorem directaT (R C : Finset Linea) (s : ℝ) (t : Perfil) (i j : Linea) :
    directa (punta t.1) (punta t.2) (eTorres R C s) i j =
      if t = (true,true) then campoT R C s i j else 0 := by
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;>
    simp [directa,eTorres,totalPaq,atomoPaq,mon,cuenta,letra,gCamino,elemental,
      longitud,punta,campoT]

theorem baseT (R C : Finset Linea) (s : ℝ) (i j : Linea) :
    base (tramosTorres R C s) i j = identidadT i j - campoT R C s i j := by
  simpa [tramo,base] using extremoT R C s 1 i j

open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open ReinasInserta
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

theorem gram (i j : Linea) :
    ReinasCierreDos.Productos.sitio (indice Y) i j =
      ∑ a ∈ range (ordenInsercion J n), ∑ v ∈ fibrasFila (catalogo n U) L,
        fija (escalon (2*r) (columnasGram (columna n) (viva L Y.x) i j v) a) *
          (PowerSeries.X:Dos)^(a+1) := by
  simp only [ReinasCierreDos.Productos.sitio,indice,Cadenas.indiceH,hPaq,jetsPaq,sum_product]

end Nucleo

end
end ReinasC2Paso.Ensamble
