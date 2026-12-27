import ReinasTriple

/-! Tres inserciones. Evaluación sin sitios y reducción de los sitios ordinarios a tres sumas universales. -/
namespace ReinasEnlace.Triple
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

variable {D : Diagrama} {T : Tablero} {X : Campos T}
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)


open ReinasNexos.Cadenas

open ReinasTriple.Catalogo

section Nudos
open ReinasTerna.Puerto (entrada primero)
open ReinasNexos.Paralelas (triple Perm)

def arma (t : (Fam × Fam) × Perm) := triple t.1.1 t.1.2 t.2

theorem armaInyectiva : Function.Injective arma := by
  rintro ⟨⟨F,G⟩,σ⟩ ⟨⟨F',G'⟩,σ'⟩ h
  have hF : F = F' := congrArg (fun d => Diagrama.fam d 0) h
  have hG : G = G' := congrArg (fun d => Diagrama.fam d 1) h
  subst F' G'
  have he : σ = σ' := Paralelas.triple_inj F G h
  rw [he]

def solo (T : Tablero) := (unos T).filter fun d => d.q = 0

theorem armado (T : Tablero) : univ.image arma ⊆ solo T := by
  intro D hD
  obtain ⟨⟨⟨F,G⟩,σ⟩,_,rfl⟩ := mem_image.mp hD
  change triple F G σ ∈ solo T
  have ha := Paralelas.forma F G σ
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact ((sumasFinitas 1 T).1.choose_spec.1 _).mpr
      ⟨ha.valida,Paralelas.conexo F G σ,rfl,Paralelas.coste F G σ⟩
  · refine ⟨by rw [ha.sinSitios,Paralelas.tres],?_,fun _ => rfl,?_⟩
    · intro i
      exact (Nat.not_lt_zero _ i.isLt).elim
    · rw [ha.sinSitios]
      omega

theorem sinCruce (hD : D ∈ solo (Balance.motor Y).T) (hn : D ∉ univ.image arma) :
    configuracion Y D = 0 := by
  obtain ⟨hD,hq⟩ := mem_filter.mp hD
  obtain ⟨hD,hd⟩ := mem_filter.mp hD
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 (Balance.motor Y).T).1.choose_spec.1 D).mp hD
  have hk : (enlaces D).card = 3 := by
    have := hd.1
    exact (show D.k = 3 by omega)
  have hbad : ∃ p ∈ enlaces D, ¬ Cruza D p := by
    apply Classical.byContradiction
    intro hn'
    have hall (p) (hp : p ∈ enlaces D) : Cruza D p := by
      by_contra hh
      exact hn' ⟨p,hp,hh⟩
    obtain ⟨p,hp,r,hr,hne⟩ := one_lt_card.mp (show 1 < (enlaces D).card by omega)
    have hs := (cierraParalelas hv hq hm (hd.2.2.1 hq) hk hp hr hne.symm
      (hall p hp) (hall r hr)).1
    have hf : Paralelas.Forma (D.fam 0) (D.fam 1) D := by
      refine ⟨hv,hq,hm,hd.2.2.1 hq,rfl,rfl,hs,?_⟩
      intro a ha
      obtain ⟨k,l,t,u,ht,hu,hw,_,_⟩ := hall a ha
      rw [hu,ht]
      simp [Puerto.vertice,hw]
    obtain ⟨σ,he⟩ := Paralelas.recupera hf
    exact hn (mem_image.mpr ⟨((D.fam 0,D.fam 1),σ),mem_univ _,he.symm⟩)
  obtain ⟨p,hp,hb⟩ := hbad
  obtain ⟨k,t,hk',hk''⟩ := deNudo hq hm (mem_filter.mp hp).1
  obtain ⟨l,u,hl,hl'⟩ := deNudo hq hm (v_par hv (mem_filter.mp hp).1).1
  have he : k = l := by
    by_contra h
    exact hb ⟨k,l,t,u,hk',hl,h,hk'',hl'⟩
  subst l
  have hp' : p ∈ D.primeros := mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have hz (x : Linea) : ReinasRetorno.Marca.nucleo Y (primero D) p x x = 0 := by
    have hg (a : Finset ℕ) :
        columnasGram (columna n) (viva L Y.x) x x a = fun _ => 0 := by
      funext z
      simp [columnasGram]
    have hz' : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
    simp [ReinasRetorno.Marca.nucleo,ReinasTriple.Catalogo.sinMarca hv hm hp,Cuadrado.H,hg,hz']
  rw [configuracion,dif_pos hq]
  dsimp only [posicion]
  refine sum_eq_zero fun lam _ => ?_
  have hw (pos : Fin D.q → Fin n × Fin n) :
      entrada (Balance.motor Y).T D pos lam 0 p
        (ReinasRetorno.Marca.nucleo Y (primero D) p) = 0 := by
    have hc := (mem_filter.mp hp).2.1
    subst p
    simp [entrada,ReinasTerna.Puerto.orienta,hc,hl,Puerto.esNudo,Diagrama.lineaP,hz]
  rw [prod_eq_zero hp' (hw _),mul_zero,mul_zero]

def campo (x y : Linea) : ℂ :=
  if x ∈ soporte n L ∧ y ∈ soporte n L then
    Cuadrado.H n (catalogo n U) L (viva L Y.x) x y else 0

theorem simetria (x y : Linea) : campo Y x y = campo Y y x := by
  rw [campo,campo,Cuadrado.simetria _ _ _ _ x y]
  simp only [and_comm]

theorem arista (F G : Fam) (σ : Perm)
    (pos : Fin (triple F G σ).q → Fin n × Fin n) (lam : Fin 2 → ℤ)
    (v : Puerto) (hv : v ∈ enlaces (triple F G σ)) :
    entrada (Balance.motor Y).T (triple F G σ) pos lam 0 v
      (ReinasRetorno.Marca.nucleo Y (primero (triple F G σ)) v) =
      campo Y (F,lam 0) (G,lam 1) := by
  have hk := ReinasTriple.Catalogo.sinMarca (Paralelas.valido F G σ) rfl hv
  have he : ReinasRetorno.Marca.nucleo Y (primero (triple F G σ)) v = campo Y := by
    funext x y
    simp only [ReinasRetorno.Marca.nucleo,if_neg hk,campo]
  rw [he,entrada,(mem_filter.mp hv).2.1]
  rcases Paralelas.dosLados F G σ (mem_filter.mp hv).1 with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [Paralelas.izq]
    simp [ReinasTerna.Puerto.orienta,Puerto.esNudo,Diagrama.lineaP,
      Paralelas.L,Paralelas.R,Paralelas.triple]
  · rw [Paralelas.der]
    simp [ReinasTerna.Puerto.orienta,Puerto.esNudo,Diagrama.lineaP,
      Paralelas.L,Paralelas.R,Paralelas.triple]
    exact simetria Y _ _

theorem unaBijeccion (F G : Fam) (σ : Perm) :
    let T := (Balance.motor Y).T
    configuracion Y (triple F G σ) =
      ∑ a ∈ T.lineas F, ∑ b ∈ T.lineas G, (1/18:ℂ) * campo Y (F,a) (G,b)^3 := by
  intro T
  have hq := (Paralelas.forma F G σ).sinSitios
  letI : IsEmpty (Fin (triple F G σ).q) := ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
  rw [configuracion,dif_pos hq,
    ← Abiertas.dosLineas (F:=F) (G:=G) T σ (fun x y => (1/18:ℂ)*campo Y x y^3)]
  dsimp only [posicion]
  refine sum_congr rfl fun lam _ => ?_
  have hk : (enlaces (triple F G σ)).card = 3 := Paralelas.tres F G σ
  rw [Fintype.prod_empty,one_mul,Paralelas.factorTriple,
    ← Abiertas.todos (Paralelas.forma F G σ),
    prod_congr rfl (fun v hv => arista Y F G σ _ lam v hv),prod_const,hk]

def cero := ∑ D ∈ solo (Balance.motor Y).T, configuracion Y D

theorem seis : cero Y = (1/3:ℂ) *
    ∑ x ∈ soporte n L, ∑ y ∈ soporte n L, campo Y x y ^ 3 := by
  rw [cero,← sum_subset (armado (Balance.motor Y).T)
    (fun D hD hn => sinCruce Y hD hn),sum_image armaInyectiva.injOn]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← ReinasRetorno.Axial.sumaDos n s L (fun x y => campo Y x y ^ 3),mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun G _ => ?_
  simp only [arma,unaBijeccion,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hc : Fintype.card Perm = 6 := by
    norm_num [Perm,Paralelas.Tres,Fintype.card_perm,Nat.factorial]
  rw [hc,← mul_assoc]
  norm_num
  rfl

theorem paralelo : cero Y = (1/3:ℂ) *
    ∑ x ∈ soporte n L, ∑ y ∈ soporte n L,
      Cuadrado.H n (catalogo n U) L (viva L Y.x) x y ^ 3 := by
  rw [seis]
  congr 1
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [campo,if_pos ⟨hx,hy⟩]

end Nudos

def ordinarios := ∑ D ∈ unos (Balance.motor Y).T with D.q ≠ 0, configuracion Y D

theorem separa : finitos Y = cero Y + ordinarios Y :=
  (sum_filter_add_sum_filter_not (unos (Balance.motor Y).T) (fun D => D.q = 0) (configuracion Y)).symm


section Atomos
open ReinasTriple
open ReinasTriple.Casilla (torre reina en tope comun fuerza fija)
open ReinasTriple.Sitio (peso recorta sumando)

/-- Número ordenado de pares de líneas comunes distintas. -/
def cuenta (a b e : Finset ℕ) : ℂ :=
  ((a ∩ b ∩ e).card:ℂ) * (((a ∩ b ∩ e).card - 1:ℕ):ℂ)

theorem cuentaPar {A : Finset ℕ} (h : A ⊆ L) (z : ℂ) :
    (∑ i ∈ L, ∑ j ∈ L, if i ∈ A ∧ j ∈ A ∧ i ≠ j then z else 0) =
      z * ((A.card:ℂ) * ((A.card-1:ℕ):ℂ)) := by
  have hh (i) (_hi : i ∈ L) :
      (∑ j ∈ L, if i ∈ A ∧ j ∈ A ∧ i ≠ j then z else 0) =
        if i ∈ A then ((A.card-1:ℕ):ℂ) * z else 0 := by
    by_cases h' : i ∈ A
    · have he : L.filter (fun j => j ∈ A ∧ i ≠ j) = A.erase i := by
        ext j
        rw [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.2.symm,h.2.1⟩,fun w => ⟨h w.2,w.2,w.1.symm⟩⟩
      simp only [h',true_and,if_true]
      rw [← sum_filter,he,sum_const,card_erase_of_mem h',nsmul_eq_mul]
    simp [h']
  have he : L.filter (fun i => i ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun w => ⟨h w,w⟩⟩
  rw [sum_congr rfl hh,← sum_filter,he,sum_const,nsmul_eq_mul]
  ring

theorem porAtomos :
    let X := fibrasFila (catalogo n U) L
    let u := dx (viva L Y.x) 0
    (∑ x ∈ soporte n L, ∑ y ∈ soporte n L,
      Cuadrado.H n (catalogo n U) L (viva L Y.x) x y ^ 3) = Suma.total X u cuenta := by
  intro X u
  let H := Cuadrado.H n (catalogo n U) L (viva L Y.x)
  let f (i j : ℕ) (a : Finset ℕ) := if j ∈ a then (if i ∈ a then u a else 0) else 0
  let g (i j : ℕ) (a b e : Finset ℕ) :=
    if i ∈ a ∩ b ∩ e ∧ j ∈ a ∩ b ∩ e ∧ i ≠ j then u a * u b * u e else 0
  have he (i) (hi : i ∈ L) (j) (_hj : j ∈ L) :
      H (nombre n i) (nombre n j) ^ 3 = ∑ a ∈ X, ∑ b ∈ X, ∑ e ∈ X, g i j a b e := by
    by_cases hij : i = j
    · subst j
      have hv (a : Finset ℕ) : columnasGram (columna n) (viva L Y.x)
          (nombre n i) (nombre n i) a = fun _ => 0 := by funext z; simp [columnasGram]
      have hz : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
      simp [H,Cuadrado.H,hv,hz,g]
    have hh : H (nombre n i) (nombre n j) = ∑ a ∈ X, f i j a :=
      Cuadrado.entrada n i j (Margenes.derivada Y hi)
    rw [hh,pow_succ,pow_two,sum_mul_sum]
    simp only [sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have hv (a : Finset ℕ) : f i j a = if i ∈ a ∧ j ∈ a then u a else 0 := by
      by_cases hi : i ∈ a <;> by_cases hj : j ∈ a <;> simp [hi,hj,f]
    have ht : i ∈ a ∩ b ∩ e ∧ j ∈ a ∩ b ∩ e ∧ i ≠ j ↔
        (i ∈ a ∧ j ∈ a) ∧ (i ∈ b ∧ j ∈ b) ∧ (i ∈ e ∧ j ∈ e) := by
      simp only [mem_inter,hij,not_false_eq_true,and_true]
      tauto
    unfold g
    simp only [ht,hv]
    by_cases ha : i ∈ a ∧ j ∈ a <;> by_cases hb : i ∈ b ∧ j ∈ b <;>
      by_cases hE : i ∈ e ∧ j ∈ e <;> simp only [ha,hb,hE,if_true,if_false,true_and,
        false_and,and_true,and_false,zero_mul,mul_zero]
  unfold soporte
  simp only [sum_image (inyectivo n).injOn]
  dsimp only [H] at he
  rw [sum_congr rfl (fun i hi => sum_congr rfl (he i hi))]
  have perm (i) : (∑ j ∈ L, ∑ a ∈ X, ∑ b ∈ X, ∑ e ∈ X, g i j a b e) =
      ∑ a ∈ X, ∑ b ∈ X, ∑ e ∈ X, ∑ j ∈ L, g i j a b e := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  rw [sum_congr rfl (fun i _ => perm i),sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  exact cuentaPar (A:=a ∩ b ∩ e)
    (inter_subset_left.trans (inter_subset_left.trans (mem_filter.mp ha).2)) _

variable {a a₁ e : Finset ℕ} (I : Finset (Finset ℕ)) (u : Finset ℕ → ℂ)

theorem unaEtiqueta (ha : a ∈ fibrasFila (catalogo n U) L)
    (hb : a₁ ∈ fibrasFila (catalogo n U) L) (he : e ∈ fibrasFila (catalogo n U) L) :
    u a * u a₁ * u e * cuenta a a₁ e =
    ∑ p : Fin n × Fin n, recorta u p a * recorta u p a₁ * recorta u p e * cuenta a a₁ e := by
  by_cases h : (a ∩ a₁ ∩ e).card ≤ 1
  · have hz : cuenta a a₁ e = 0 := by
      rw [cuenta,show (a ∩ a₁ ∩ e).card - 1 = 0 by omega,Nat.cast_zero,mul_zero]
    simp only [hz,mul_zero,sum_const_zero]
  have ht : 2 ≤ (a ∩ a₁ ∩ e).card := by omega
  have h₁ : 2 ≤ (a ∩ a₁).card := ht.trans (card_le_card inter_subset_left)
  obtain ⟨p,hp,hq⟩ := comun ha hb h₁
  obtain ⟨q,he'⟩ := fija he (ht.trans (card_le_card inter_subset_right))
  have hap : 2 ≤ (a ∩ e).card := ht.trans (card_le_card
    (subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right))
  have heq := fuerza hp he' hap
  subst q
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · simp [recorta,hp,hq,he']
  intro q _ hn
  have hh : ¬en a q := fun hq' => hn (fuerza hq' hq h₁)
  simp [recorta,hh]


theorem enCasilla (x : Fin n × Fin n) :
    Suma.total I (recorta u x) cuenta =
      2 * ((peso I u (torre x) + peso I u (reina x))^3 + 5 * peso I u (reina x)^3) := by
  have hw : Suma.total I (recorta u x) cuenta =
      ∑ a ∈ I, recorta u x a * ∑ b ∈ I, recorta u x b * ∑ e ∈ I, recorta u x e * cuenta a b e := by
    simp only [Suma.total,mul_sum,mul_assoc]
  rw [hw]
  have hr : (reina x).card = 4 := ReinasMascara.cardCuatro _ _
  simp only [sumando I u x]
  norm_num [cuenta,inter_eq_left.mpr (tope x),inter_eq_right.mpr (tope x),ReinasTriple.Casilla.dos,hr]
  ring

theorem cubos :
    let I := fibrasFila (catalogo n U) L
    let u := dx (viva L Y.x) 0
    cero Y = (2/3:ℂ) * ∑ x : Fin n × Fin n,
      ((peso I u (torre x) + peso I u (reina x))^3 + 5*peso I u (reina x)^3) := by
  intro I u
  have he : Suma.total I u cuenta =
      ∑ x : Fin n × Fin n, Suma.total I (recorta u x) cuenta := by
    unfold Suma.total
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun e he => unaEtiqueta u ha hb he
  rw [paralelo,porAtomos]
  change (1/3:ℂ) * Suma.total I u cuenta = _
  rw [he]
  simp only [enCasilla,← mul_sum]
  ring

end Atomos

open ReinasTriple.Casilla (torre reina)
open ReinasTriple.Sitio (peso)

/-- El objetivo de los sitios restantes pierde el monomio puramente axial. -/
def restante :=
  let I := fibrasFila (catalogo n U) L
  let u := dx (viva L Y.x) 0
  ∑ x : Fin n × Fin n, (4*peso I u (torre x) + 5*peso I u (reina x)) * peso I u (reina x)^2

theorem resta :
    ReinasTriple.Fila.puertos Y = 6 * (cero Y + restante Y) := by
  rw [ReinasTriple.Fila.porPuertos,cubos]
  dsimp only [ReinasTriple.Fila.casillas,ReinasTriple.Sitio.fisica,restante]
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold ReinasTriple.Sitio.pol
  ring

theorem criterio (h : 3 ≤ ordenInsercion J n) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 ↔
      ordinarios Y = restante Y := by
  rw [ReinasTriple.Fila.inventario Y h,separa,resta]
  constructor
  · intro hh
    linear_combination -(1/6)*hh
  · intro hh
    rw [hh]

section Fijacion
open ReinasTerna.Puerto (entrada primero)
open ReinasRetorno.Marca (indices nucleo)
open ReinasMascara (cuatro)

def activo (x : Fin n × Fin n) :=
  peso (fibrasFila (catalogo n U) L) (dx (viva L Y.x) 0) (reina x)

def fijo (x : Fin n × Fin n) (D : Diagrama) :=
  let T := (Balance.motor Y).T
  let lam := indices (T:=T) D x
  Paralelas.factor T D * ∏ a ∈ D.primeros,
    entrada T D (fun _ => x) lam 0 a (nucleo Y (primero D) a)

/-- Los nudos no libres reciben todos su etiqueta desde la misma casilla.
El caso de una casilla inactiva se anula antes de fijar las etiquetas. -/
theorem etiquetas (x : Fin n × Fin n) (hD : D ∈ unos (Balance.motor Y).T) (hq : D.q ≠ 0) :
    posicion Y D (fun _ => x) = activo Y x ^ D.q * fijo Y x D := by
  let T := (Balance.motor Y).T
  obtain ⟨hD,hd⟩ := mem_filter.mp hD
  obtain ⟨hv,_,_,_⟩ := ((sumasFinitas 1 T).1.choose_spec.1 D).mp hD
  have hf := hd.2.2.2 (Nat.pos_of_ne_zero hq)
  have he : ReinasRetorno.Marca.sitio Y x = activo Y x := rfl
  dsimp only [posicion]
  simp only [prod_const,card_univ,Fintype.card_fin,he]
  by_cases hu : cuatro x.1 x.2 ∈ fibrasFila (catalogo n U) L
  · let l := indices (T:=T) D x
    have hl : l ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)) := by
      refine Fintype.mem_piFinset.mpr fun k => ?_
      exact (Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (D.fam k,l k)).mpr
        (Ordinarios.vive Y hu (D.fam k))
    rw [sum_eq_single_of_mem l hl]
    · exact mul_left_comm _ _ _
    · intro lam _ hn
      have hz := ReinasRetorno.Marca.fija (T:=T) hv hf x lam hn 0 (nucleo Y (primero D))
      rw [hz,mul_zero,mul_zero]
  · have hz : activo Y x = 0 := if_neg hu
    simp [hz,zero_pow hq]

def positivos (T : Tablero) := (unos T).filter fun d => d.q ≠ 0

def precio (x : Fin n × Fin n) (q : ℕ) :=
  ∑ D ∈ positivos (Balance.motor Y).T with D.q = q, fijo Y x D

theorem porSitios :
    ordinarios Y =
      ∑ x : Fin n × Fin n, (activo Y x * precio Y x 1 +
        activo Y x ^ 2 * precio Y x 2 + activo Y x ^ 3 * precio Y x 3) := by
  have hs (D) (hD : D ∈ positivos (Balance.motor Y).T) :
      configuracion Y D = ∑ x : Fin n × Fin n, activo Y x ^ D.q * fijo Y x D := by
    obtain ⟨hm,hq⟩ := mem_filter.mp hD
    rw [configuracion,dif_neg hq]
    exact sum_congr rfl fun x _ => etiquetas Y x hm hq
  change (∑ D ∈ positivos (Balance.motor Y).T, configuracion Y D) = _
  rw [sum_congr rfl hs,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [precio,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hm,hq⟩ := mem_filter.mp hD
  have hk := (mem_filter.mp hm).2.1
  rcases (show D.q = 1 ∨ D.q = 2 ∨ D.q = 3 by omega) with h | h | h <;> norm_num [h]

end Fijacion

section Contraccion
open ReinasTerna.Puerto (entrada primero)
open ReinasRetorno.Marca (indices nucleo)
open ReinasFisica.Ordinarios (signo referencia)

/-- Lectura de las cuatro familias, con diagonal cero. -/
def matriz (x : Fin n × Fin n) (F G : Fam) :=
  campo Y (Ordinarios.sitio x F) (Ordinarios.sitio x G)

def arco (M : Fam → Fam → ℂ) (D : Diagrama) (a : Puerto) :=
  signo D a * (if D.tipo a = .campo then M (D.famP a) (D.famP (D.par a)) else 1)

def coeficiente (M : Fam → Fam → ℂ) (q : ℕ) :=
  ∑ D ∈ positivos referencia with D.q = q,
    Paralelas.factor referencia D * ∏ a ∈ D.primeros, arco M D a

theorem etiquetasFijas (hm : D.marca = none) (x : Fin n × Fin n)
    {a : Puerto} (ha : a ∈ D.Puertos) :
    let T := (Balance.motor Y).T
    D.lineaP T (fun _ => x) (indices (T:=T) D x) 0 a = Ordinarios.sitio x (D.famP a) := by
  intro T
  cases a with
  | marca => simp [marca_mem,hm] at ha
  | sitio i F =>
    rw [Diagrama.lineaP,dif_pos ((sitio_mem _ _ _).mp ha).1]
    rfl
  | nudo k t =>
    rw [Diagrama.lineaP,dif_pos ((nudo_mem _ _ _).mp ha).1]
    rfl

theorem porArista (hv : D.Valido) (hm : D.marca = none) (x : Fin n × Fin n)
    {a : Puerto} (ha : a ∈ D.primeros) :
    let T := (Balance.motor Y).T
    entrada T D (fun _ => x) (indices (T:=T) D x) 0 a (nucleo Y (primero D) a) =
      arco (matriz Y x) D a := by
  intro T
  have hp := (mem_filter.mp ha).1
  have hb := (v_par hv hp).1
  have hx := etiquetasFijas Y hm x hp
  have hy := etiquetasFijas Y hm x hb
  dsimp only at hx hy
  cases ht : D.tipo a with
  | identidad =>
    have hf := (v_ident hv hp ht).1
    cases h₁ : a.esNudo <;> cases h₂ : (D.par a).esNudo <;>
      simp [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,arco,signo,delta,
        ht,h₁,h₂,T,hx,hy,hf]
  | campo =>
    have hk := ReinasTriple.Catalogo.sinMarca hv hm
      (v:=a) (mem_filter.mpr ⟨hp,ht,(mem_filter.mp ha).2⟩)
    have he : nucleo Y (primero D) a = campo Y := by
      funext i j
      simp only [nucleo,if_neg hk,campo]
    have hs := simetria Y (Ordinarios.sitio x (D.famP (D.par a)))
      (Ordinarios.sitio x (D.famP a))
    cases h₁ : a.esNudo <;> cases h₂ : (D.par a).esNudo <;>
      simp [entrada,ReinasTerna.Puerto.orienta,arco,signo,ht,h₁,h₂,T,hx,hy,he,matriz,hs]

theorem universal (T : Tablero) : positivos T = positivos referencia := by
  ext D
  simp only [positivos,unos,mem_filter,(sumasFinitas 1 T).1.choose_spec.1,
    (sumasFinitas 1 referencia).1.choose_spec.1]

theorem contrae (x : Fin n × Fin n) (q : ℕ) :
    precio Y x q = coeficiente (matriz Y x) q := by
  rw [precio,coeficiente,universal]
  refine sum_congr rfl fun D hD => ?_
  have hm' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hD).1).1).1
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 referencia).1.choose_spec.1 D).mp hm'
  have hf : Paralelas.factor (Balance.motor Y).T D = Paralelas.factor referencia D := by
    simp [Paralelas.factor,Diagrama.pesoMarca,hm]
  dsimp only [fijo]
  rw [hf]
  exact congrArg (Paralelas.factor referencia D * ·)
    (prod_congr rfl fun a ha => porArista Y hv hm x ha)

def valor (M : Fam → Fam → ℂ) (z : ℂ) :=
  z * coeficiente M 1 + z^2 * coeficiente M 2 + z^3 * coeficiente M 3

theorem contraccion : ordinarios Y =
    ∑ x : Fin n × Fin n, valor (matriz Y x) (activo Y x) := by
  rw [porSitios]
  simp only [contrae,valor]

theorem reduccion (h : 3 ≤ ordenInsercion J n) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 ↔
      (∑ x : Fin n × Fin n, valor (matriz Y x) (activo Y x)) = restante Y := by
  rw [criterio Y h,contraccion]

end Contraccion

section DosPesos

def base (x : Fin n × Fin n) :=
  peso (fibrasFila (catalogo n U) L) (dx (viva L Y.x) 0) (torre x)

def ejes (F : Fam) : Prop := F = .R ∨ F = .C

def modelo (t z : ℂ) (F G : Fam) :=
  if F = G then 0 else (if ejes F ∧ ejes G then t else 0) + z

theorem enTorre {x : Fin n × Fin n} {i : ℕ} {F : Fam}
    (he : nombre n i = Ordinarios.sitio x F) :
    i ∈ torre x ↔ ejes F := by
  have h₁ : nombre n x.1.val = (.R,(x.1.val:ℤ)) := by simp [nombre,x.1.isLt]
  have h₂ : nombre n (n+x.2.val) = (.C,(x.2.val:ℤ)) := by
    simp only [nombre,if_neg (by omega : ¬ n+x.2.val < n),if_pos (by omega : n+x.2.val < 2*n)]
    exact Prod.ext rfl (by dsimp; omega)
  rw [← ReinasMetas.Exterior.pertenece n i,he]
  cases F <;> simp [soporte,torre,h₁,h₂,Ordinarios.sitio,idx,ejes]

theorem matrizDos {x : Fin n × Fin n} (hx : reina x ∈ fibrasFila (catalogo n U) L) :
    matriz Y x = modelo (base Y x) (activo Y x) := by
  funext F G
  rw [matriz,campo,if_pos ⟨Ordinarios.vive Y hx F,Ordinarios.vive Y hx G⟩,modelo]
  by_cases h : F = G
  · subst G
    have hg (a : Finset ℕ) :
        columnasGram (columna n) (viva L Y.x) (Ordinarios.sitio x F) (Ordinarios.sitio x F) a =
        fun _ => 0 := by funext z; simp [columnasGram]
    have hz : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
    simp [Cuadrado.H,hg,hz]
  rw [if_neg h]
  have hs (J₀ : Fam) : Ordinarios.sitio x J₀ ∈ soporte n (reina x) :=
    UnSitio.enCasilla s L x J₀
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (hs F)
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (hs G)
  have hn : i ≠ j := by
    intro hij
    exact h (congrArg Prod.fst (hi'.symm.trans ((congrArg (nombre n) hij).trans hj')))
  let I := fibrasFila (catalogo n U) L
  let u := dx (viva L Y.x) 0
  let f (a : Finset ℕ) := if i ∈ a ∧ j ∈ a then (1:ℂ) else 0
  rw [← hi',← hj',Cuadrado.entrada n i j (Margenes.derivada Y ((mem_filter.mp hx).2 hi))]
  have hh (a) (ha : a ∈ I) :
      (if j ∈ a then if i ∈ a then u a else 0 else 0) =
        ReinasTriple.Sitio.recorta u x a * f a := by
    by_cases ha' : j ∈ a
    · by_cases ha'' : i ∈ a
      · have hw : 2 ≤ (a ∩ reina x).card :=
          one_lt_card.mpr ⟨i,mem_inter.mpr ⟨ha'',hi⟩,j,mem_inter.mpr ⟨ha',hj⟩,hn⟩
        obtain ⟨p,hp⟩ := ReinasTriple.Casilla.fija ha (hw.trans (card_le_card inter_subset_left))
        have he := ReinasTriple.Casilla.fuerza hp
          (show ReinasTriple.Casilla.en (reina x) x from Or.inr rfl) hw
        subst p
        simp [f,ReinasTriple.Sitio.recorta,hp,ha',ha'']
      simp [f,ha',ha'']
    simp [f,ha']
  change (∑ a ∈ I, (if j ∈ a then if i ∈ a then u a else 0 else 0)) = _
  rw [sum_congr rfl hh,ReinasTriple.Sitio.sumando]
  simp only [f,enTorre hi',enTorre hj',hi,hj,and_self,if_true,mul_one]
  by_cases hax : ejes F ∧ ejes G <;> simp [base,activo,hax,I,u]

theorem dosPesos :
    ordinarios Y = ∑ x : Fin n × Fin n, valor (modelo (base Y x) (activo Y x)) (activo Y x) := by
  rw [contraccion]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : reina x ∈ fibrasFila (catalogo n U) L
  · rw [matrizDos Y h]
  have he : activo Y x = 0 := if_neg h
  simp [he,valor]


theorem polinomio (h : 3 ≤ ordenInsercion J n) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 ↔
      (∑ x : Fin n × Fin n, valor (modelo (base Y x) (activo Y x)) (activo Y x)) = restante Y := by
  rw [criterio Y h,dosPesos]

theorem desdeUniversal (h : 3 ≤ ordenInsercion J n)
    (hp : ∀ t z : ℂ, valor (modelo t z) z = (4*t+5*z)*z^2) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 := by
  apply (polinomio Y h).mpr
  exact sum_congr rfl fun x _ => hp (base Y x) (activo Y x)

end DosPesos

section Interpolacion
open ReinasFisica.Ordinarios (signo referencia)

/-- Forma lineal de cada arista del campo. Las identidades sólo aportan signo. -/
theorem lineal (F G : Fam) (t z : ℂ) :
    modelo t z F G = modelo 1 0 F G * t + modelo 0 1 F G * z := by
  by_cases h : F = G <;> by_cases k : ejes F ∧ ejes G <;> simp [modelo,h,k]

theorem campos (D : Diagrama) (M : Fam → Fam → ℂ) :
    (∏ a ∈ D.primeros, arco M D a) =
      (∏ a ∈ D.primeros, signo D a) *
      ∏ a ∈ enlaces D, M (D.famP a) (D.famP (D.par a)) := by
  have he : D.primeros.filter (fun a => D.tipo a = .campo) = enlaces D := by
    ext a
    simp only [Diagrama.primeros,enlaces,mem_filter]
    tauto
  unfold arco
  rw [prod_mul_distrib,← he,prod_filter]

def interp (t z u v w : ℂ) :=
  (z*t*(t-z)/2)*u + (z*(z^2-t^2))*v + (z*t*(t+z)/2)*w

theorem formaTermino {q : ℕ} {P : Finset Puerto} (hq : 0 < q) (hk : q + P.card = 3)
    (c d : ℂ) (f g : Puerto → ℂ) (t z : ℂ) :
    let A := fun (t z : ℂ) => z^q * (c * (d * ∏ a ∈ P, (f a * t + g a * z)))
    A t z = interp t z (A (-1) 1) (A 0 1) (A 1 1) := by
  dsimp only
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with h|h|h
  · obtain ⟨a,b,hn,he⟩ := card_eq_two.mp (show P.card = 2 by omega)
    simp only [h,he,prod_pair hn,interp]
    ring
  · obtain ⟨a,he⟩ := card_eq_one.mp (show P.card = 1 by omega)
    simp only [h,he,prod_singleton,interp]
    ring
  · have he := card_eq_zero.mp (show P.card = 0 by omega)
    simp only [h,he,prod_empty,interp]
    ring

theorem porTermino {q : ℕ} (hm : D ∈ positivos referencia) (he : D.q = q) (t z : ℂ) :
    let A := fun (t z : ℂ) => z^q * (Paralelas.factor referencia D *
      ∏ a ∈ D.primeros, arco (modelo t z) D a)
    A t z = interp t z (A (-1) 1) (A 0 1) (A 1 1) := by
  subst q
  obtain ⟨hu,hq⟩ := mem_filter.mp hm
  have hk : D.q + (enlaces D).card = 3 := (mem_filter.mp hu).2.1
  let f (t z : ℂ) (a : Puerto) := modelo t z (D.famP a) (D.famP (D.par a))
  have hh (u v : ℂ) : (∏ a ∈ enlaces D, modelo u v (D.famP a) (D.famP (D.par a))) =
      ∏ a ∈ enlaces D, (f 1 0 a * u + f 0 1 a * v) :=
    prod_congr rfl (fun a _ => lineal _ _ u v)
  simp only [campos,hh]
  exact formaTermino (Nat.pos_of_ne_zero hq) hk _ _ (f 1 0) (f 0 1) t z

theorem porGrado (q : ℕ) (t z : ℂ) :
    let A := fun (t z : ℂ) => z^q * coeficiente (modelo t z) q
    A t z = interp t z (A (-1) 1) (A 0 1) (A 1 1) := by
  dsimp only [coeficiente]
  simp only [interp,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun D hD => ?_
  exact porTermino (mem_filter.mp hD).1 (mem_filter.mp hD).2 t z

theorem porValor (t z : ℂ) :
    valor (modelo t z) z = interp t z (valor (modelo (-1) 1) 1)
      (valor (modelo 0 1) 1) (valor (modelo 1 1) 1) := by
  have h₁ := porGrado 1 t z
  have h₂ := porGrado 2 t z
  have h₃ := porGrado 3 t z
  simp only [interp,valor,pow_one,one_pow] at h₁ h₂ h₃ ⊢
  rw [h₁,h₂,h₃]
  ring

/-- La parte universal del cierre se reduce a tres números del catálogo. -/
theorem interpola (p : valor (modelo (-1) 1) 1 = 1 ∧ valor (modelo 0 1) 1 = 5 ∧
    valor (modelo 1 1) 1 = 9) :
    ∀ t z : ℂ, valor (modelo t z) z = (4*t+5*z)*z^2 := by
  intro t z
  rw [porValor,p.1,p.2.1,p.2.2,interp]
  ring

theorem tresValores (h : 3 ≤ ordenInsercion J n)
    (p : valor (modelo (-1) 1) 1 = 1 ∧ valor (modelo 0 1) 1 = 5 ∧ valor (modelo 1 1) 1 = 9) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 :=
  desdeUniversal Y h (interpola p)

end Interpolacion

end
end ReinasEnlace.Triple
