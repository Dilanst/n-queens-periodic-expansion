import ReinasRealiza

/-! Redes sin sitios ni marca. Cada incidencia axial de H tiene suma cero. -/
namespace ReinasUnion.Vacio
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasComponentes ReinasNexos ReinasInserta ReinasDiscos
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFisica ReinasFibras.Insercion
open ReinasTrayecto hiding soporte accion valor
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 3800000
set_option maxRecDepth 2800
variable {D : Diagrama} {T : Tablero} {X : Campos T} {v a : Puerto}
variable {n s J p : ℕ} {L R C U : Finset ℕ} {b B K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

def H := Cuadrado.H n (catalogo n U) L (viva L Y.x)

theorem simetria (i j : Linea) : H Y i j = H Y j i :=
  Cuadrado.simetria _ _ _ _ i j

theorem diagonal (i : Linea) : H Y i i = 0 := by
  have hy (a) : columnasGram (columna n) (viva L Y.x) i i a = fun _ => 0 := by
    funext z
    simp [columnasGram]
  have hz : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
  simp [H,Cuadrado.H,hy,hz]

/-- Cada átomo que contiene una línea axial contiene exactamente una línea de
cada eje. Al sumar la segunda entrada de H recuperamos la derivada del margen. -/
theorem margenes {A : Finset ℕ} (ha : A = R ∨ A = C)
    {i : Linea} (hi : i ∈ soporte n R ∪ soporte n C) :
    ∑ j ∈ soporte n A, H Y i j = 0 := by
  have hq : ∃ k ∈ R ∪ C, nombre n k = i := by
    rw [mem_union] at hi
    rcases hi with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ⟨k,mem_union_left _ hk,rfl⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ⟨k,mem_union_right _ hk,rfl⟩
  obtain ⟨k,hk,rfl⟩ := hq
  have hm := Margenes.derivada Y ((union_subset Y.H.filas Y.H.cols) hk)
  have hc (e) (he : e ∈ fibrasFila (catalogo n U) L) (h : k ∈ e) : (e ∩ A).card = 1 := by
    obtain ⟨heq,hle⟩ := Y.H.ejes e he
    have hp : 0 < (e ∩ R).card ∨ 0 < (e ∩ C).card := by
      rcases mem_union.mp hk with hx|hx
      · exact Or.inl (card_pos.mpr ⟨k,mem_inter.mpr ⟨h,hx⟩⟩)
      · exact Or.inr (card_pos.mpr ⟨k,mem_inter.mpr ⟨h,hx⟩⟩)
    rcases ha with rfl|rfl <;> omega
  unfold soporte H
  rw [sum_image (inyectivo n).injOn]
  simp_rw [fun j => Cuadrado.entrada n k j hm]
  rw [sum_comm]
  refine Eq.trans ?_ hm
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter,show A.filter (fun j => j ∈ e) = e ∩ A by ext; simp [and_comm],
    sum_const,nsmul_eq_mul]
  by_cases h : k ∈ e
  · simp [h,hc e he h]
  simp [h]

include Y in
theorem familia (F : Fam) (hf : Extremos.eje F) :
    (soporte n L).filter (fun i => i.1 = F) = soporte n R ∨
    (soporte n L).filter (fun i => i.1 = F) = soporte n C := by
  have ha : (soporte n L).filter (fun i => i.1 = .R) = soporte n (ejesF n L) := by
    ext i
    have hsub : ejesF n L ⊆ L := fun _ h => (enFilas.mp h).1
    exact mem_filter.trans ⟨fun h => (Extremos.filaSoporte h.1).mpr h.2,fun h =>
      ⟨restringe n hsub h,(Extremos.filaSoporte (restringe n hsub h)).mp h⟩⟩
  have hb : (soporte n L).filter (fun i => i.1 = .C) = soporte n (ejesC n L) := by
    ext i
    have hsub : ejesC n L ⊆ L := fun _ h => (enColumnas.mp h).1
    exact mem_filter.trans ⟨fun h => (Extremos.columnaSoporte h.1).mpr h.2,fun h =>
      ⟨restringe n hsub h,(Extremos.columnaSoporte (restringe n hsub h)).mp h⟩⟩
  rcases Ordinarios.ejes Y with ⟨hR,hC⟩|⟨hC,hR⟩ <;>
    rcases hf with rfl|rfl <;> simp [ha,hb,hR,hC]

include Y in
theorem enEje {i : Linea} (hi : i ∈ soporte n L) (he : Extremos.eje i.1) :
    i ∈ soporte n R ∪ soporte n C := by
  have hu : i ∈ (soporte n L).filter (fun j => j.1 = i.1) := mem_filter.mpr ⟨hi,rfl⟩
  rcases familia Y i.1 he with h|h
  · exact mem_union_left _ (h ▸ hu)
  · exact mem_union_right _ (h ▸ hu)

theorem porFamilia {i : Linea} (hi : i ∈ soporte n R ∪ soporte n C)
    (F : Fam) (hf : Extremos.eje F) :
    ∑ z ∈ (Balance.motor Y).T.lineas F, H Y i (F,z) = 0 := by
  change (∑ z ∈ ((soporte n L).filter (fun l => l.1 = F)).image Prod.snd,
    H Y i (F,z)) = 0
  have he : Function.Injective (fun x : ℤ => (F,x)) := fun _ _ h => (Prod.mk.inj h).2
  rw [← sum_image he.injOn (f:=H Y i)]
  have hg : ((((soporte n L).filter (fun l => l.1 = F)).image Prod.snd).image
      (fun z => (F,z))) = (soporte n L).filter (fun l => l.1 = F) := by
    rw [image_image]
    let S := (soporte n L).filter (fun l => l.1 = F)
    refine Eq.trans ?_ (show S.image id = S from image_id)
    exact image_congr (fun x hx => Prod.ext (mem_filter.mp hx).2.symm rfl)
  rw [hg]
  rcases familia Y F hf with h|h
  · rw [h];exact margenes Y (Or.inl rfl) hi
  · rw [h];exact margenes Y (Or.inr rfl) hi

section Paquetes

/-- Una inserción del jet inicial con los dos tramos visibles por separado.
Mantener los dos indicadores conserva el grado auxiliar. -/
def modelo (a b : Bool) : Cadena := prolonga ⟨[],fun _ => a⟩ 0 b

theorem identifica (a b u v : Bool) (d : ℕ) :
    prolonga ⟨[],fun _ => u⟩ d v = modelo a b ↔ u = a ∧ d = 0 ∧ v = b := by
  constructor
  · intro h
    have h₀ := congrArg (fun c => c.usaCampo 0) h
    have h₁ := congrArg (fun c => c.usaCampo 1) h
    have hd := congrArg Cadena.sitios h
    simp [modelo,ReinasCorrespondencia.prolonga,longitud] at h₀ h₁ hd
    exact ⟨h₀,hd,h₁⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem distingue {a b u v : Bool} (h : modelo a b = modelo u v) : a = u ∧ b = v :=
  ⟨((identifica u v a b 0).mp h).1,((identifica u v a b 0).mp h).2.2⟩

variable (S : Finset Linea) {P W : MatPaq}

def tramo (β : TramosB P) (a : Bool) (i j : Linea) :=
  ∑ x ∈ (P i j).claves, if β i j x = a then (P i j).peso x else 0

theorem valor (R C : Finset Linea) (s : ℝ) (a : Bool) (i j : Linea) :
    tramo (tramosTorres R C s) a i j =
      if a then -(dTorres R C s i j:ℂ) else if i = j then 1 else 0 := by
  unfold tramo
  simp only [pTorres,unePaq,sum_sigma,sum_range_succ]
  cases a <;> simp [tramosTorres,escalaPaq,eTorres,atomoPaq]

theorem caminoUno (β : TramosB P) (δ : GradosH W) (a b : Bool) (i j : Linea) :
    (∑ x ∈ (camino S P W 1 i j).claves with leeCamino S β δ 1 i j x = modelo a b,
      (camino S P W 1 i j).peso x) =
      ∑ k ∈ S, (∑ u ∈ S, tramo β a i u * Cadenas.bajoH δ u k) * tramo β b k j := by
  unfold Cadenas.bajoH tramo
  rw [sum_filter]
  simp only [camino,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  change (if prolonga ⟨[],fun _ => β i u x⟩ (δ u k y) (β k j w) = modelo a b then
    ((P i u).peso x * (W u k).peso y) * (P k j).peso w else 0) = _
  rw [identifica]
  by_cases h₁ : β i u x = a <;> by_cases h₂ : δ u k y = 0 <;>
    by_cases h₃ : β k j w = b <;> simp [h₁,h₂,h₃]

theorem aristaUno (Z : MatPaq) (β : TramosB P) (δ : GradosH W)
    (N : ℕ) (h : 0 < N) (a b : Bool) (i j : Linea) :
    (∑ x ∈ (arista S Z P W N i j).claves with leeArista S Z β δ N i j x = modelo a b,
      (arista S Z P W N i j).peso x) =
      ∑ k ∈ S, (∑ u ∈ S, tramo β a i u * Cadenas.bajoH δ u k) * tramo β b k j := by
  rw [← caminoUno, sum_filter]
  have he (x) : leeArista S Z β δ N i j x = modelo a b → x.1 = 1 := by
    intro hx
    rw [← longitudArista S Z β δ N i j x,hx]
    rfl
  simp only [arista,unePaq,sum_sigma]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (Nat.succ_lt_succ h))]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    change (if leeCamino S β δ 1 i j x = modelo a b then
      (-1:ℂ)^0 * (camino S P W 1 i j).peso x else 0) = _
    rw [pow_zero,one_mul]
  · intro l _ hl
    refine sum_eq_zero fun x _ => ?_
    exact if_neg (fun hh => hl (he ⟨l,x⟩ hh))

theorem aristaCero (Z : MatPaq) (β : TramosB P) (δ : GradosH W)
    (N : ℕ) (i j : Linea) (x) :
    leeArista S Z β δ N i j x = elemental ↔ longitud (leeArista S Z β δ N i j x) = 0 := by
  constructor
  · intro h
    rw [h]
    rfl
  · rw [longitudArista]
    intro h
    simp [leeArista,h]

end Paquetes

def eje (n : ℕ) (R C : Finset ℕ) := soporte n R ∪ soporte n C

theorem corta (i : Linea) {j : Linea} (hj : j ∈ eje n R C) :
    ∑ u ∈ soporte n L, Ordinarios.nucleo Y i u * H Y u j = 0 := by
  let A := soporte n R
  let B := soporte n C
  have hs : A ∪ B ⊆ soporte n L := union_subset (restringe n Y.H.filas) (restringe n Y.H.cols)
  have hd : Disjoint A B := separadas n Y.H.separa
  have ha : ∑ u ∈ A, H Y j u = 0 := margenes Y (Or.inl rfl) hj
  have hb : ∑ u ∈ B, H Y j u = 0 := margenes Y (Or.inr rfl) hj
  have hz (x : Linea) (_ : x ∈ soporte n L) (hx : x ∉ A ∪ B) :
      Ordinarios.nucleo Y i x * H Y x j = 0 := by
    simp only [A,B,mem_union,not_or] at hx
    simp [Ordinarios.nucleo,dTorres,filaT,hx.1,hx.2]
  rw [← sum_subset hs hz,sum_union hd]
  have h₁ : ∑ u ∈ A, Ordinarios.nucleo Y i u * H Y u j = 0 := by
    let d := (if i ∈ A then 3/(4*(s:ℝ)) else if i ∈ B then -(1/(4*(s:ℝ))) else 0)
    have he (u) (hu : u ∈ A) : Ordinarios.nucleo Y i u * H Y u j = (d:ℂ) * H Y j u := by
      have hn : u ∉ B := disjoint_left.mp hd hu
      rw [simetria Y u j]
      dsimp [A,B] at hu hn
      simp [Ordinarios.nucleo,dTorres,filaT,d,A,B,hu,hn]
    rw [sum_congr rfl he,← mul_sum,ha,mul_zero]
  have h₂ : ∑ u ∈ B, Ordinarios.nucleo Y i u * H Y u j = 0 := by
    let d := (if i ∈ A then -(1/(4*(s:ℝ))) else if i ∈ B then 3/(4*(s:ℝ)) else 0)
    have he (u) (hu : u ∈ B) : Ordinarios.nucleo Y i u * H Y u j = (d:ℂ) * H Y j u := by
      have hn : u ∉ A := disjoint_left.mp hd.symm hu
      rw [simetria Y u j]
      dsimp [A,B] at hu hn
      simp [Ordinarios.nucleo,dTorres,filaT,d,A,B,hu,hn]
    rw [sum_congr rfl he,← mul_sum,hb,mul_zero]
  rw [h₁,h₂,zero_add]

def bloque (a : Bool) (i j : Linea) :=
  if a then -Ordinarios.nucleo Y i j else if i = j then (1:ℂ) else 0

theorem contraeIzq (a : Bool) {i j : Linea} (hi : i ∈ soporte n L) (hj : j ∈ eje n R C) :
    (∑ u ∈ soporte n L, bloque Y a i u * H Y u j) = if a then 0 else H Y i j := by
  cases a
  · simp [bloque,ite_mul,hi]
  · simp [bloque,neg_mul,sum_neg_distrib,corta Y i hj]

/-- En extremos axiales, todo tramo de campo anula el término por márgenes.
La convolución de las dos identidades deja el jet inicial. -/
theorem contraeAmbos (a b : Bool) {i j : Linea}
    (hi : i ∈ eje n R C) (hj : j ∈ eje n R C) (z : ℂ) :
    (∑ k ∈ soporte n L, (∑ u ∈ soporte n L,
      bloque Y a i u * (z * H Y u k)) * bloque Y b k j) =
      if a = false ∧ b = false then z * H Y i j else 0 := by
  have hs : eje n R C ⊆ soporte n L := union_subset (restringe n Y.H.filas) (restringe n Y.H.cols)
  have hh (k : Linea) (hk : k ∈ eje n R C) :
      (∑ u ∈ soporte n L, bloque Y a i u * (z * H Y u k)) =
        z * (if a then 0 else H Y i k) := by
    rw [← contraeIzq Y a (hs hi) hk,mul_sum]
    exact sum_congr rfl fun u _ => mul_left_comm _ _ _
  cases b
  · rw [sum_eq_single_of_mem j (hs hj),hh j hj]
    · cases a <;> simp [bloque]
    · intro k _ hne
      simp [bloque,hne]
  have he (k : Linea) (hk : k ∉ eje n R C) : Ordinarios.nucleo Y k j = 0 := by
    simp only [eje,mem_union,not_or] at hk
    simp [Ordinarios.nucleo,dTorres,hk.1,hk.2]
  have ht := corta Y j hi
  have hx (k : Linea) (hk : k ∈ soporte n L) :
      (∑ u ∈ soporte n L, bloque Y a i u * (z * H Y u k)) * bloque Y true k j =
        (if a then 0 else -z) * (Ordinarios.nucleo Y j k * H Y k i) := by
    have hf : Ordinarios.nucleo Y j k = Ordinarios.nucleo Y k j :=
      congrArg Complex.ofReal (simetriaTorres (separadas n Y.H.separa) s j k)
    rw [hf]
    by_cases hy : k ∈ eje n R C
    · rw [hh k hy,simetria Y k i]
      cases a <;> simp [bloque]
      ring
    simp [bloque,he k hy]
  rw [sum_congr rfl hx,← mul_sum,ht,mul_zero]
  simp


section Perfil

structure Forma (D : Diagrama) : Prop where
  valida : D.Valido
  vacio : D.marca = none
  sinSitios : D.q = 0

theorem nudo (h : Forma D) (ha : a ∈ D.Puertos) : a.esNudo = true := by
  obtain ⟨k,t,rfl,_⟩ := Cadenas.deNudo h.sinSitios h.vacio ha
  rfl

theorem campo (h : Forma D) (ha : a ∈ D.Puertos) : D.tipo a = .campo := by
  cases ht : D.tipo a with
  | campo => rfl
  | identidad =>
    exact ((v_ident h.valida ha ht).2 ⟨nudo h ha,nudo h (v_par h.valida ha).1⟩).elim

theorem todos (h : Forma D) : enlaces D = D.primeros := by
  ext p
  exact mem_filter.trans ⟨fun he => mem_filter.mpr ⟨he.1,he.2.2⟩,fun he =>
    ⟨(mem_filter.mp he).1,campo h (mem_filter.mp he).1,(mem_filter.mp he).2⟩⟩

def recta (c : Cadena) : Prop :=
  (longitud c = 0 → c = elemental) ∧
  (longitud c = 1 → c.sitios.sum = 0 → ∃ t : Bool × Bool, c = modelo t.1 t.2)

theorem aristaRecta {P W : MatPaq} (S : Finset Linea) (Z : MatPaq)
    (β : TramosB P) (δ : GradosH W) (N : ℕ) (i j : Linea) (x) :
    recta (leeArista S Z β δ N i j x) := by
  refine ⟨(aristaCero S Z β δ N i j x).mpr,?_⟩
  intro hl
  rw [longitudArista] at hl
  obtain ⟨l,x⟩ := x
  change l = 1 at hl
  subst l
  obtain ⟨k,⟨u,p,w⟩,q⟩ := x
  change (prolonga ⟨[],fun _ => β i u p⟩ (δ u k w) (β k j q)).sitios.sum = 0 → _
  intro hz
  refine ⟨(β i u p,β k j q), (identifica _ _ _ _ _).mpr ⟨rfl,?_,rfl⟩⟩
  simpa [ReinasCorrespondencia.prolonga] using hz

def regular (E : Etiquetas X) :=
  ∀ i j (x : (X.campo i j).indice), recta (E.campo i j x)

theorem fisica : regular (Balance.motor Y).etiquetas :=
  aristaRecta (soporte n L) (eTorres (soporte n R) (soporte n C) s)
    (tramosTorres (soporte n R) (soporte n C) s)
    (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n U) L)
      (columnasGram (columna n) (viva L Y.x))) (ordenInsercion J n)

theorem parRecto {E : Etiquetas X} (he : regular E) (z : ℝ) (i j : Linea)
    (t : Tipo) (a b : Bool) (ht : t = .campo) (ha : a = true) (hb : b = true) :
    ∀ x, recta (codigoParZ E z i j t a b x) := by
  subst t a b
  exact he i j

theorem fichaRecta {E : Etiquetas X} (he : regular E) (h : Forma D)
    (i : (redAbierta X D).indice) (p : Puerto) : recta ((fichasRed E D i).cadena p) := by
  obtain ⟨pos,lam,mu,b,a⟩ := i
  change recta (if hp : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,hp⟩) else elemental)
  split
  next hp =>
    have hm := (mem_filter.mp hp).1
    exact parRecto he (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
      (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
      (campo h hm) (nudo h hm) (nudo h (v_par h.valida hm).1) _
  exact ⟨fun _ => rfl,fun hx => by cases hx⟩

def clave (D : Diagrama) (v : Puerto) (t : Bool × Bool) : Ficha D :=
  ⟨fun _ => 0,fun p => if p = v then modelo t.1 t.2 else elemental⟩

def perfil (v : Puerto) (t : Bool × Bool) (A : Ficha D) :=
  ∀ p ∈ enlaces D, A.cadena p = (clave D v t).cadena p

theorem identificaFicha {E : Etiquetas X} (h : Forma D) (i : (redAbierta X D).indice)
    {t : Bool × Bool} (hv : v ∈ enlaces D) (hp : perfil v t (fichasRed E D i)) :
    fichasRed E D i = clave D v t := by
  have hf : (fichasRed E D i).cadena = (clave D v t).cadena := by
    funext a
    by_cases ha : a ∈ enlaces D
    · exact hp a ha
    have hn : a ≠ v := fun he => ha (he.symm ▸ hv)
    rw [todos h] at ha
    obtain ⟨pos,lam,mu,b,u⟩ := i
    simp [fichasRed,ha,clave,hn]
  have ho : (fichasRed E D i).orden = (clave D v t).orden := by
    funext a
    exact (Nat.not_lt_zero a.val (h.sinSitios ▸ a.isLt)).elim
  exact congrArg₂ (Ficha.mk (D:=D)) ho hf

theorem unico {E : Etiquetas X} (he : regular E) (h : Forma D)
    (i : (redAbierta X D).indice) (ha : gradoSitios (fichasRed E D i) = 1) :
    ∃! z : Puerto × Bool × Bool, z.1 ∈ enlaces D ∧ perfil z.1 z.2 (fichasRed E D i) := by
  let A := fichasRed E D i
  obtain ⟨p,hp,hl,_⟩ := ReinasEmpareja.Vacio.cadenaUno A h.sinSitios ha
  have hh : (∑ a ∈ enlaces D, (longitud (A.cadena a) + (A.cadena a).sitios.sum)) ≤ 1 :=
    (Nat.le_add_left _ _).trans ha.le
  rw [← add_sum_erase _ _ hp] at hh
  obtain ⟨t,ht⟩ := (fichaRecta he h i p).2 hl (show (A.cadena p).sitios.sum = 0 by omega)
  refine ⟨(p,t),⟨hp,?_⟩,?_⟩
  · intro a hq
    change A.cadena a = (clave D p t).cadena a
    by_cases hne : a = p
    · subst a
      simpa [clave] using ht
    have hs := single_le_sum (f:=fun q => longitud (A.cadena q) + (A.cadena q).sitios.sum)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hq⟩)
    dsimp only at hs
    have hz := (fichaRecta he h i a).1 (show longitud (A.cadena a) = 0 by omega)
    simpa [clave,hne] using hz
  · rintro ⟨a,b⟩ ⟨_,hb⟩
    have he' := hb p hp
    change A.cadena p = (clave D a b).cadena p at he'
    by_cases hne : p = a
    · subst a
      have hbt : modelo b.1 b.2 = modelo t.1 t.2 := by simpa [clave] using he'.symm.trans ht
      exact Prod.ext rfl (Prod.ext (distingue hbt).1 (distingue hbt).2)
    have hz : longitud (A.cadena p) = 0 := by rw [he'];simp [clave,hne,longitud,elemental]
    omega


end Perfil

open ReinasNexos.Paralelas (factor)

def pieza (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool) : ℂ :=
  ∑ i ∈ (redAbierta X D).claves with perfil v t (fichasRed E D i), (redAbierta X D).peso i

theorem gradoClave (hf : Forma D) (hv : v ∈ enlaces D) (t : Bool × Bool) :
    gradoSitios (clave D v t) = 1 := by
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have hi := i.isLt; have := hf.sinSitios; omega⟩
  unfold gradoSitios
  rw [sum_of_isEmpty,zero_add,sum_eq_single_of_mem v hv]
  · simp [clave,modelo,ReinasCorrespondencia.prolonga,longitud]
  · intro p _ hn
    simp [clave,hn,elemental,longitud]

/-- La ficha recupera todos los grados antes de agrupar las aperturas. Cada
apertura de la red pertenece a un único enlace y un único par de tramos. -/
theorem separa {E : Etiquetas X} (he : regular E) (hf : Forma D) (g : ℕ) :
    porGrados (redAbierta X D) (grados (fichasRed E) D) 1 g =
      ∑ z ∈ (enlaces D ×ˢ (univ : Finset (Bool × Bool))) with
        gradoAuxiliar (clave D z.1 z.2) = g, pieza E D z.1 z.2 := by
  unfold porGrados pieza
  let Z := (enlaces D ×ˢ (univ : Finset (Bool × Bool))).filter
    (fun z => gradoAuxiliar (clave D z.1 z.2) = g)
  change _ = ∑ z ∈ Z, ∑ i ∈ (redAbierta X D).claves with perfil z.1 z.2 (fichasRed E D i),
    (redAbierta X D).peso i
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : grados (fichasRed E) D i = (1,g)
  · obtain ⟨z,⟨hm,hp⟩,hu⟩ := unico he hf i (congrArg Prod.fst h)
    have hg : gradoAuxiliar (clave D z.1 z.2) = g := by
      rw [← identificaFicha hf i hm hp]
      exact congrArg Prod.snd h
    have hz : z ∈ Z := mem_filter.mpr ⟨mem_product.mpr ⟨hm,mem_univ _⟩,hg⟩
    rw [if_pos h,sum_eq_single_of_mem z hz,if_pos hp]
    intro p hm' hn
    exact if_neg (fun hy => hn (hu p ⟨(mem_product.mp (mem_filter.mp hm').1).1,hy⟩))
  rw [if_neg h]
  symm
  refine sum_eq_zero fun z hz => if_neg fun hp => h ?_
  obtain ⟨hm,hg⟩ := mem_filter.mp hz
  have hv := (mem_product.mp hm).1
  simp [grados,identificaFicha hf i hv hp,gradoClave hf hv,hg]

def lee (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) : ℂ :=
  ∑ a ∈ (parAbierto X D pos lam mu p).claves with
    leePuerto E D pos lam mu p a = (clave D v t).cadena p, (parAbierto X D pos lam mu p).peso a

theorem extrae (E : Etiquetas X) (D : Diagrama) (v : Puerto) (t : Bool × Bool)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hf : Forma D) (b : ∀ i : Fin D.q,
    (X.sitio (D.dirs i) (pos i).1 (pos i).2).indice) :
    (∑ a ∈ (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).claves with
      perfil v t (fichasRed E D ⟨pos,lam,mu,b,a⟩),
      (prodPaq (fun p : D.primeros => parAbierto X D pos lam mu p)).peso a) =
    ∏ p ∈ enlaces D, lee E D v t pos lam mu p := by
  rw [todos hf,← prod_attach D.primeros (lee E D v t pos lam mu),← univ_eq_attach]
  refine Abiertas.filtroProducto (fun p : D.primeros => parAbierto X D pos lam mu p)
    (fun p a => leePuerto E D pos lam mu p a = (clave D v t).cadena p) _ ?_
  intro a
  unfold perfil
  rw [todos hf]
  have hh (p) (hp : p ∈ D.primeros) :
      (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
        leePuerto E D pos lam mu p (a ⟨p,hp⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp]
  constructor
  · intro h p
    rw [← hh p p.property]
    exact h p p.property
  · intro h p hp
    rw [hh p hp]
    exact h ⟨p,hp⟩

theorem desarma (E : Etiquetas X) (hf : Forma D) (v : Puerto) (t : Bool × Bool) :
    pieza E D v t =
      ∑ pos : Fin D.q → Fin T.n × Fin T.n,
        ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
          factor T D * ∏ p ∈ enlaces D, lee E D v t pos lam 0 p := by
  letI : IsEmpty (Fin D.q) := ⟨fun i => by have hi := i.isLt; have := hf.sinSitios; omega⟩
  unfold pieza
  rw [sum_filter]
  simp only [redAbierta,escalaPaq,unePaq,sum_sigma]
  refine sum_congr rfl fun pos _ => sum_congr rfl fun lam _ => ?_
  rw [show D.lineasMarca T = {0} by simp [Diagrama.lineasMarca,hf.vacio],sum_singleton]
  let A := fun i : Fin D.q => X.sitio (D.dirs i) (pos i).1 (pos i).2
  let B := fun p : D.primeros => parAbierto X D pos lam 0 p
  simp only [terminoAbierto,escalaPaq,cruzaPaq,sum_product]
  calc
    _ = ∑ b ∈ (prodPaq A).claves, factor T D * ((prodPaq A).peso b *
        (∑ a ∈ (prodPaq B).claves with perfil v t (fichasRed E D ⟨pos,lam,0,b,a⟩),
          (prodPaq B).peso a)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_filter,mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp [factor,mul_assoc,A,B]
    _ = _ := by
      have he (b : (prodPaq A).indice) :
          (∑ a ∈ (prodPaq B).claves with perfil v t (fichasRed E D ⟨pos,lam,0,b,a⟩),
            (prodPaq B).peso a) = ∏ p ∈ enlaces D, lee E D v t pos lam 0 p :=
        extrae E D v t pos lam 0 hf b
      simp_rw [he]
      rw [← mul_sum,Abiertas.sinSitios]

def campoLeido (E : Etiquetas X) (c : Cadena) (x y : Linea) :=
  ∑ a ∈ (X.campo x y).claves with E.campo x y a = c, (X.campo x y).peso a

theorem campoKK (E : Etiquetas X) (c : Cadena) (e : ℝ) (x y : Linea)
    (t : Tipo) (a b : Bool) (ht : t = .campo) (ha : a = true) (hb : b = true) :
    (∑ i ∈ (paqueteParZ (X:=X) e x y t a b).claves with
        codigoParZ E e x y t a b i = c,
      (paqueteParZ (X:=X) e x y t a b).peso i) = campoLeido E c x y := by
  subst t a b
  rfl

theorem leeNudos (E : Etiquetas X) (hf : Forma D) (v : Puerto) (t : Bool × Bool) {p : Puerto}
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (hp : p ∈ enlaces D) :
    lee E D v t pos lam 0 p =
      campoLeido E ((clave D v t).cadena p) (D.lineaP T pos lam 0 p) (D.lineaP T pos lam 0 (D.par p)) := by
  obtain ⟨hp,ht,_⟩ := mem_filter.mp hp
  have hn (q) (hq : q ∈ D.Puertos) : q.esNudo = true := by
    obtain ⟨k,t,rfl,_⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hq
    rfl
  exact campoKK E ((clave D v t).cadena p) (D.entrada T pos lam 0 p) (D.lineaP T pos lam 0 p)
    (D.lineaP T pos lam 0 (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
    ht (hn _ hp) (hn _ (v_par hf.valida hp).1)

theorem campoElemental (x y : Linea) :
    campoLeido (Balance.motor Y).etiquetas elemental x y = Ordinarios.nucleo Y x y := by
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  refine Eq.trans ?_ (Paralelas.baseEq S A E s (2*r) N I W x y)
  unfold campoLeido
  refine sum_congr ?_ (fun _ _ => rfl)
  exact filter_congr fun i _ => aristaCero S (eTorres A E s) (tramosTorres A E s)
    (Cadenas.indiceH (2*r) N I W) N x y i

theorem campoInsertado (hN : 0 < ordenInsercion J n) (a b : Bool) {x y : Linea}
    (hx : x ∈ eje n R C) (hy : y ∈ eje n R C) :
    campoLeido (Balance.motor Y).etiquetas (modelo a b) x y =
      if a = false ∧ b = false then ((2*r:ℝ):ℂ) * H Y x y else 0 := by
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  let N := ordenInsercion J n
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  refine (aristaUno S (eTorres A E s) (tramosTorres A E s)
    (Cadenas.indiceH (2*r) N I W) N hN a b x y).trans ?_
  simp only [valor,Cadenas.bajoJets (2*r) N I W hN]
  exact contraeAmbos Y a b hx hy (2*r:ℝ)

def resto (s : ℕ) (D : Diagrama) (v : Puerto) :=
  ∏ a ∈ (enlaces D).erase v, Ordinarios.par (Ordinarios.natural (D.famP a))
    (Ordinarios.natural (D.famP (D.par a))) / (s:ℂ)

/-- En cada nudo hay al menos tres puertos. La arista distinguida cubre a lo
sumo dos de ellos, incluso si da una vuelta. Otro puerto fuerza un eje. -/
theorem axial (hf : Forma D) (hv : v ∈ enlaces D) (hr : resto s D v ≠ 0)
    {k : ℕ} (hk : k < D.m) : Extremos.eje (D.fam k) := by
  have hb (a : Puerto) (ha : a ∈ (enlaces D).erase v) :
      Extremos.eje (D.famP a) ∧ Extremos.eje (D.famP (D.par a)) := by
    have hx : Ordinarios.par (Ordinarios.natural (D.famP a))
        (Ordinarios.natural (D.famP (D.par a))) ≠ 0 := by
      intro h
      exact hr (prod_eq_zero ha (by rw [h,zero_div]))
    cases h₁ : D.famP a <;> cases h₂ : D.famP (D.par a) <;>
      simp [Ordinarios.par,Ordinarios.natural,h₁,h₂,Extremos.eje] at hx ⊢
  have ht (a : Puerto) (ha : a.vertice = .nudo k) : D.famP a = D.fam k := by
    cases a <;> simp [Puerto.vertice] at ha
    subst_vars
    rfl
  by_contra hn
  have he := Cadenas.demanda hf.valida hf.sinSitios hf.vacio hk
  rw [sum_eq_single_of_mem v hv] at he
  · have := v_puertos hf.valida hk
    unfold Cadenas.cargaNudo at he
    split_ifs at he <;> omega
  intro a ha hn'
  obtain ⟨ha',hh⟩ := hb a (mem_erase.mpr ⟨hn',ha⟩)
  have h₁ : a.vertice ≠ .nudo k := fun h => hn ((ht a h) ▸ ha')
  have h₂ : (D.par a).vertice ≠ .nudo k := fun h => hn ((ht (D.par a) h) ▸ hh)
  simp [Cadenas.cargaNudo,h₁,h₂]

/-- Intercambio involutivo de una coordenada y una copia libre de su etiqueta. -/
theorem promedia {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℤ)
    (k : ι) (hk : 0 < (S k).card) (f : (ι → ℤ) → ℂ)
    (hf : ∀ l ∈ Fintype.piFinset S, ∑ z ∈ S k, f (Function.update l k z) = 0) :
    ∑ l ∈ Fintype.piFinset S, f l = 0 := by
  let A := Fintype.piFinset S ×ˢ S k
  let u := fun p : (ι → ℤ) × ℤ => (Function.update p.1 k p.2, p.1 k)
  have hu (p) (hp : p ∈ A) : u p ∈ A := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,Fintype.mem_piFinset.mp ha k⟩
    intro i
    by_cases hi : i = k
    · subst i
      simpa [u] using hb
    simpa [u,Function.update_of_ne hi] using (Fintype.mem_piFinset.mp ha i)
  have hv (p) : u (u p) = p := by
    simp [u]
  have ht : (∑ p ∈ A, f p.1) = ∑ p ∈ A, f (Function.update p.1 k p.2) := by
    refine sum_bij' (fun p _ => u p) (fun p _ => u p) hu hu (fun p _ => hv p)
      (fun p _ => hv p) ?_
    intro p _
    exact congrArg (fun w => f w.1) (hv p).symm
  dsimp only [A] at ht
  rw [sum_product,sum_product,sum_eq_zero hf] at ht
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hk.ne')

def asigna (T : Tablero) (D : Diagrama) :=
  Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k))

theorem vigente {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D)
    (k : Fin D.m) : (D.fam k,lam k) ∈ soporte n L :=
  (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.fam k,lam k)).mp
    (Fintype.mem_piFinset.mp hl k)

theorem centra (k l : Fin D.m) (hk : Extremos.eje (D.fam k)) (hl : Extremos.eje (D.fam l)) :
    ∑ lam ∈ asigna (Balance.motor Y).T D, H Y (D.fam k,lam k) (D.fam l,lam l) = 0 := by
  by_cases he : k = l
  · subst l
    simp [diagonal Y]
  unfold asigna
  refine promedia _ l ?_ _ ?_
  · rw [Ordinarios.tamEje Y _ hl]
    exact Y.hs
  intro lam h
  simp only [Function.update_self, Function.update_of_ne he]
  exact porFamilia Y (enEje Y (vigente Y h k) hk) _ hl

theorem vivo (hf : Forma D) {lam : Fin D.m → ℤ} (hl : lam ∈ asigna (Balance.motor Y).T D)
    (pos : Fin D.q → Fin n × Fin n) (ha : a ∈ D.Puertos) :
    let x := D.lineaP (Balance.motor Y).T pos lam 0 a
    x ∈ soporte n L ∧ x.1 = D.famP a := by
  obtain ⟨k,t,rfl,hk⟩ := Cadenas.deNudo hf.sinSitios hf.vacio ha
  simp only [Diagrama.lineaP,dif_pos hk]
  exact ⟨vigente Y hl ⟨k,hk⟩,rfl⟩

theorem productoResto (hf : Forma D) (v : Puerto) (t : Bool × Bool)
    (pos : Fin D.q → Fin n × Fin n) {lam : Fin D.m → ℤ}
    (hl : lam ∈ asigna (Balance.motor Y).T D) :
    (∏ a ∈ (enlaces D).erase v, lee (Balance.motor Y).etiquetas D v t pos lam 0 a) =
      resto s D v := by
  refine prod_congr rfl fun a ha => ?_
  obtain ⟨hne,hm⟩ := mem_erase.mp ha
  have hp := (mem_filter.mp hm).1
  obtain ⟨hx,hx'⟩ := vivo Y hf hl pos hp
  obtain ⟨hy,hy'⟩ := vivo Y hf hl pos (v_par hf.valida hp).1
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast Y.hs.ne'
  rw [leeNudos (Balance.motor Y).etiquetas hf v t pos lam hm,show (clave D v t).cadena a = elemental by simp [clave,hne],
    campoElemental Y,eq_div_iff hn,mul_comm,Ordinarios.escala Y,Ordinarios.canonico Y hx hy,hx',hy']

theorem sumaInsertada (hN : 0 < ordenInsercion J n) (hf : Forma D)
    (hv : v ∈ enlaces D) (hr : resto s D v ≠ 0) (t : Bool × Bool)
    (pos : Fin D.q → Fin n × Fin n) :
    ∑ lam ∈ asigna (Balance.motor Y).T D, lee (Balance.motor Y).etiquetas D v t pos lam 0 v = 0 := by
  have hp := (mem_filter.mp hv).1
  obtain ⟨k,i,hk,hkm⟩ := Cadenas.deNudo hf.sinSitios hf.vacio hp
  obtain ⟨l,j,hl,hlm⟩ := Cadenas.deNudo hf.sinSitios hf.vacio (v_par hf.valida hp).1
  let k' : Fin D.m := ⟨k,hkm⟩
  let l' : Fin D.m := ⟨l,hlm⟩
  let z : ℂ := if t.1 = false ∧ t.2 = false then ((2*r:ℝ):ℂ) else 0
  have ha := axial hf hv hr hkm
  have hb := axial hf hv hr hlm
  have he (lam) (h : lam ∈ asigna (Balance.motor Y).T D) :
      lee (Balance.motor Y).etiquetas D v t pos lam 0 v =
        z * H Y (D.fam k,lam k') (D.fam l,lam l') := by
    rw [leeNudos (Balance.motor Y).etiquetas hf v t pos lam hv,show (clave D v t).cadena v = modelo t.1 t.2 by simp [clave],
      hl,hk]
    simp only [Diagrama.lineaP,dif_pos hkm,dif_pos hlm]
    refine (campoInsertado Y hN t.1 t.2 (enEje Y (vigente Y h k') ha)
      (enEje Y (vigente Y h l') hb)).trans ?_
    simp [z,ite_mul,k',l']
  rw [sum_congr rfl he,← mul_sum,centra Y k' l' ha hb,mul_zero]

theorem sinPieza (hN : 0 < ordenInsercion J n) (hf : Forma D)
    (hv : v ∈ enlaces D) (t : Bool × Bool) :
    pieza (Balance.motor Y).etiquetas D v t = 0 := by
  rw [desarma _ hf]
  refine sum_eq_zero fun pos _ => ?_
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  let f := fun lam a => lee (Balance.motor Y).etiquetas D v t pos lam 0 a
  have he (lam) (h : lam ∈ asigna (Balance.motor Y).T D) :
      (∏ a ∈ enlaces D, f lam a) = f lam v * resto s D v := by
    rw [← mul_prod_erase _ _ hv]
    exact congrArg (f lam v * ·) (productoResto Y hf v t pos h)
  change (∑ lam ∈ asigna (Balance.motor Y).T D, ∏ a ∈ enlaces D, f lam a) = 0
  rw [sum_congr rfl he,← sum_mul]
  by_cases h : resto s D v = 0
  · exact mul_eq_zero_of_right _ h
  exact mul_eq_zero_of_left (sumaInsertada Y hN hf hv h t pos) _

theorem sinDiagrama (hN : 0 < ordenInsercion J n) (hf : Forma D) (g : ℕ) :
    let M := Balance.motor Y
    porGrados (redAbierta M.X D) (grados (fichasRed M.etiquetas) D) 1 g = 0 := by
  dsimp only
  rw [separa (fisica Y) hf]
  exact sum_eq_zero fun z hz => sinPieza Y hN hf (mem_product.mp (mem_filter.mp hz).1).1 z.2

/-- Anulación en cada grado auxiliar y cada coste del catálogo ordinario sin sitios. -/
theorem sinRedes (hN : 0 < ordenInsercion J n) (j g : ℕ) :
    let M := Balance.motor Y
    redes M.X (grados (fichasRed M.etiquetas))
      ((sumasFinitas j M.T).1.choose.filter fun d => d.q = 0) 1 g = 0 := by
  dsimp only [redes]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hm,hq⟩ := mem_filter.mp hd
  obtain ⟨hv,_,h,_⟩ := ((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 d).mp hm
  exact sinDiagrama Y hN ⟨hv,h,hq⟩ g

end Trabajo
end
end ReinasUnion.Vacio
