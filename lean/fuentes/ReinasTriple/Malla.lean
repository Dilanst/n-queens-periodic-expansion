import ReinasSaldo

/-! Segunda respuesta en la malla física. Los cuatro contactos de una celda
se toman antes de promediar y conservan las paridades de sus dos oblicuas. -/
namespace ReinasTriple.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open scoped Classical Matrix
noncomputable section
section Trabajo
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
variable {n : ℕ} {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

def Plano (P : Perfil) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ i j, |tablaRaiz n i j - ReinasEnergia.peso P i j| ≤ A/(n:ℝ)^2

/-- Las perturbaciones uniformes de orden inverso conservan la comparación
entre todas las mallas que refinan a la vez coordenadas y paridad. -/
theorem conserva {f g : Valor} {C : ℝ} (hf : Concorde f) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ p, |g n p - f n p| ≤ C/n) : Concorde g := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let v : Valor := fun n p => g n p - f n p
  have hv : Concorde v := by
    refine ⟨C+C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with n hn h₁ i
    have he : (n:ℝ) ≤ (i.m:ℝ) := by exact_mod_cast i.le
    have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
    have hq := zero_lt_one.trans_le hp
    have hx : |v n i.x| ≤ C/n := hk n hn i.x
    have hy : |v i.m i.y| ≤ C/n :=
      (hk i.m (hn.trans i.le) i.y).trans (div_le_div_of_nonneg_left hc hq he)
    have hh := (div_le_self hc hp).trans (le_add_of_nonneg_right hc)
    refine ⟨hx.trans hh,hy.trans hh,?_⟩
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy)) hq.le).trans_eq
      (by field_simp)
  unfold Concorde at *
  apply (hv.mas hf).igual
  filter_upwards with n i
  simp [v]

theorem tablaConcorde (hN : nucleoFisicoJ P N) (hP : Plano P) : Concorde pCel := by
  obtain ⟨A,ha,h⟩ := hP
  apply conserva (comparacionPeso hN) ha
  filter_upwards [h,eventually_ge_atTop 1] with n hn h₁ p
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
  rw [pCel,tablaCeldaV]
  exact (hn _ _).trans (div_le_div_of_nonneg_left ha (by positivity)
    (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)))

/-- Una sola línea contiene a lo sumo n casillas, incluso si se trata
de la diagonal principal. Se guarda la precisión de segundo orden. -/
theorem margenFisico (hN : nucleoFisicoJ P N) (hP : Plano P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ j : LineasD n,
      |ReinasMetas.Malla.margen (tablaRaiz n) j - areas P j| ≤ B/(n:ℝ)^2 := by
  obtain ⟨A,ha,h⟩ := hP
  obtain ⟨D,hd,hr⟩ := rectasPot hN.choose 2
  obtain ⟨E,he,hE⟩ := pesoAcotado hN.choose
  obtain ⟨L,hl,hL⟩ := acotada (tablaConcorde hN ⟨A,ha,h⟩)
  refine ⟨A*(L+E)+D,by positivity,?_⟩
  filter_upwards [h,hL,eventually_gt_atTop 0] with n hs hl' hn j
  let S := univ.filter fun p : PuntoV n => j ∈ soportePuntoV p
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast cupoPorLineaV j
  have hp : (0:ℝ) < n := by positivity
  have hq (p : PuntoV n) :
      |(tablaRaiz n p.1 p.2)^2 - (ReinasEnergia.peso P p.1 p.2)^2| ≤ A/(n:ℝ)^2 * (L+E) := by
    have ht := hl' p
    rw [pCel,tablaCeldaV] at ht
    rw [sq_sub_sq,abs_mul,mul_comm |tablaRaiz n p.1 p.2 + ReinasEnergia.peso P p.1 p.2|]
    exact mul_le_mul (hs _ _) ((abs_add_le _ _).trans (add_le_add ht (hE _ _ _)))
      (abs_nonneg _) (by positivity)
  rw [add_div]
  refine (abs_sub_le _ (ReinasMetas.Malla.margen (ReinasEnergia.peso P) j) _).trans
    (add_le_add ?_ (errorAreas hn hr j))
  rw [ReinasMetas.Malla.margen,ReinasMetas.Malla.margen,← sum_filter,← sum_filter,← mul_sub,
    ← sum_sub_distrib,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
  have hs' := (sum_le_sum (s:=S) fun p _ => hq p)
  rw [sum_const,nsmul_eq_mul] at hs'
  have ht := hs'.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ht)
    (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq (by field_simp)

/-- Las vacantes tienen aporte lineal cero. -/
theorem porLinea (hn : 0 < n) (j : LineasD n) :
    baseV n j = 3 * ReinasMetas.Malla.margen (tablaRaiz n) j := by
  let f : VectorR n := fun a => if j ∈ inc n (raiz n) a then aporte1 n a else 0
  have h : baseV n j = ∑ a ∈ interiorT n, f a := by
    rw [baseV,vecinosM,sum_filter,interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : (inc n (raiz n) a).card = 4
    · rw [if_pos ha]
    simp [f,ha,(fuenteJota a).2,campoJota]
  rw [h,sumaCeldasV,ReinasMetas.Malla.margen,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold f
  change (if j ∈ soportePuntoV p then _ else _) = _
  by_cases hj : j ∈ soportePuntoV p
  · rw [if_pos hj,if_pos hj]
    have hp : (0:ℝ) < n := by positivity
    field_simp
    nlinarith [aporteCeldaV p]
  simp [hj]

def areaCara (P : Perfil) (i : Fin 4) : Valor :=
  fun _ p => areaHoja P (ReinasEnergia.caras p.1 p.2 i)

theorem areaConcorde (hp : Fisico P) (i : Fin 4) : Concorde (areaCara P i) := by
  obtain ⟨B,hb,hB,h⟩ := controlesAreaHoja hp
  refine deVecinas ⟨B,hb,Eventually.of_forall fun _ _ => hB _⟩ ⟨6*B,by positivity,?_⟩
  intro n m x y hxy
  let k := (ReinasEnergia.caras x.1 x.2 i).1
  have hc := h k _ _ (domPuntoHoja k (geoMedio x.1) (geoMedio x.2))
    (domPuntoHoja k (geoMedio y.1) (geoMedio y.2))
  have he : |areaHoja P (centroHoja y k) - areaHoja P (centroHoja x k)| ≤ 6*B/(n:ℝ) :=
    hc.trans ((mul_le_mul_of_nonneg_left
      ((distanciaPuntoHoja k _ _ _ _).trans (add_le_add hxy.2.1 hxy.2.2)) hb).trans_eq (by ring))
  unfold k at he
  rw [centroCara x i,hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hxy.1) i,centroCara y i] at he
  exact he

def baseCara (i : Fin 4) : Valor :=
  fun n p => baseV n (caraFisicaV (Nat.zero_lt_of_lt p.1.isLt) p i)

theorem baseConcorde (hN : nucleoFisicoJ P N) (hP : Plano P) (i : Fin 4) :
    Concorde (baseCara i) := by
  obtain ⟨B,hb,h⟩ := margenFisico hN hP
  have hc : Concorde (fun n p => 3 * areaCara P i n p) := by
    have ha := areaConcorde hN.choose i
    unfold Concorde at *
    exact (cte Prueba 3).por ha
  apply conserva hc (show 0 ≤ 3*B by positivity)
  filter_upwards [h,eventually_ge_atTop 1] with n hn h₁ p
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have hy : 0 < n := h₁
  rw [baseCara,porLinea hy,areaCara,← fotoCeldaV hy,areaCodigoHoja,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((hn _).trans
    (div_le_div_of_nonneg_left hb (by positivity) (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)))) (by norm_num)

theorem diagonales (hN : nucleoFisicoJ P N) (hP : Plano P) :
    Concorde aCel ∧ Concorde bCel := by
  have h := baseConcorde hN hP
  have a := sumaFija univ baseCara h
  have b := sumaFija univ (fun i n p => (baseCara i n p)^2)
    (fun i => by unfold Concorde at *; exact (h i).pot 2)
  have ea : aCel = (fun n p => ∑ i, baseCara i n p) := by
    funext n p
    exact sumaCarasV (Nat.zero_lt_of_lt p.1.isLt) p (baseV n)
  have eb : bCel = (fun n p => ∑ i, (baseCara i n p)^2) := by
    funext n p
    exact sumaCarasV (Nat.zero_lt_of_lt p.1.isLt) p (fun j => (baseV n j)^2)
  rw [ea,eb]
  exact ⟨a,b⟩

def proyeccion (N : Nucleo Linea ReinasL2.Espacio) : Valor :=
  fun n => ReinasMetas.Malla.accion (muestraJ N.J n) (ReinasMetas.Malla.margen (tablaRaiz n))

theorem proyeccionConcorde (hN : nucleoFisicoJ P N) (hP : Plano P) :
    Concorde (proyeccion N) := by
  obtain ⟨B,hb,h⟩ := margenFisico hN hP
  obtain ⟨D,hd,d⟩ := precioMuestra hN
  apply conserva (cargaConcorde hN) (show 0 ≤ 4*(6*D*B) by positivity)
  filter_upwards [h,d,eventually_ge_atTop 1] with n hn hx h₁ p
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have ht := costeAccion (filasPerfil (show 0<n from h₁) hd hx)
    (by positivity : 0 ≤ B/(n:ℝ)^2) hn p
  exact ht.trans ((show 4 * (6*D * (B/(n:ℝ)^2)) = 4*(6*D*B)/(n:ℝ)^2 by ring).le.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0))))

theorem primeraFisica (hn : 0 < n) (X : MatV n) (p : PuntoV n) :
    razonUnoV X (atomoCeldaV p) = 3 * pCel n p - aCel n p -
      3 * ReinasMetas.Malla.accion X (ReinasMetas.Malla.margen (tablaRaiz n)) p := by
  have hc : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  have h (a : At n) : enlaceV (1+X) (atomoCeldaV p) a =
      transmisionV X (atomoCeldaV p) a := by
    rw [transmisionV,← enlaceUnidadV]
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  have ha : razonUnoV X (atomoCeldaV p) =
      campoJota n (atomoCeldaV p) - lecturaJ (1+X) (fuenteUno n) (atomoCeldaV p) := by
    simp only [razonUnoV,lecturaPorEnlacesV,h,(fuenteJota _).1]
  have he : lecturaJ (1+X) (fuenteUno n) (atomoCeldaV p) =
      lecturaJ 1 (fuenteUno n) (atomoCeldaV p) + lecturaJ X (fuenteUno n) (atomoCeldaV p) := by
    simp only [lecturaJ,Matrix.add_mulVec,ReinasMascara.lectura,Pi.add_apply,sum_add_distrib]
  rw [ha,he,campoJota,if_pos hc,cargaDesdeCuboV hn,cargaDesdeCuboV hn,← baseDesdeCuboV hn,
    pCel,aCel,accionMargen,cargaCuboV]
  have hu : (∑ q : PuntoV n, enlaceV X (atomoCeldaV p) (atomoCeldaV q) *
      (3*(tablaRaiz n q.1 q.2)^2)) =
      3 * ∑ q : PuntoV n, enlaceV X (atomoCeldaV p) (atomoCeldaV q) * (tablaRaiz n q.1 q.2)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hu]
  ring

def primeraCelda (X : Cortes) : Valor :=
  fun n p => razonUnoV (X n) (atomoCeldaV p)

theorem primeraConcorde (hN : nucleoFisicoJ P N) (hP : Plano P) :
    Concorde (primeraCelda (muestraJ N.J)) := by
  have hw := tablaConcorde hN hP
  have ha := (diagonales hN hP).1
  have hz := proyeccionConcorde hN hP
  unfold Concorde at *
  apply ((((cte Prueba 3).por hw).menos ha).menos ((cte Prueba 3).por hz)).igual
  filter_upwards [eventually_gt_atTop 0] with n hn i
  exact ⟨(primeraFisica hn _ i.x).symm,(primeraFisica (hn.trans_le i.le) _ i.y).symm⟩

theorem fisicas : ∃ (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio),
    nucleoFisicoJ P N ∧ Plano P ∧
    ∃ T D : ℝ, 0 ≤ T ∧ 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (restoGram n) (T/n) ∧
      Entradas (restoGram n - muestraJ N.J n) (D/(n:ℝ)^2) := by
  obtain ⟨P,N,a,D,hN,ha,hd,h⟩ := nucleoMuestreadoV
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  obtain ⟨A,hA,h₁⟩ := precioDiferencia hN
  refine ⟨P,N,hN,⟨a,ha,h.mono fun _ hw => hw.1⟩,
    T,D+A,ht,add_nonneg hd hA,?_⟩
  filter_upwards [h,hT,h₁,eventually_ge_atTop 1] with n hn ht' h' h₀
  refine ⟨ht',fun i j => ?_⟩
  have hq := (hn.2 i j)
  have hr := h' i j
  rw [Matrix.sub_apply] at hq hr ⊢
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have hu : (n:ℝ)^2 ≤ (n:ℝ)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hp
  rw [one_div,inv_pow,← div_eq_mul_inv] at hq
  rw [add_div]
  exact (abs_sub_le _ (cortaPerfilV P N.J n i j) _).trans
    (add_le_add (hq.trans (div_le_div_of_nonneg_left hd (by positivity) hu)) hr)

theorem concordancia :
    Concorde pCel ∧ Concorde aCel ∧ Concorde bCel ∧ Concorde (primeraCelda restoGram) := by
  obtain ⟨P,N,hN,hP,T,D,hT,hD,hh⟩ := fisicas
  have h := amplifica (X:=restoGram) (Y:=muestraJ N.J) hT hD hh
  obtain ⟨hu,ht⟩ := diagonales hN hP
  obtain ⟨C,hc,hC⟩ := ReinasDoble.Cubo.primera h
  refine ⟨tablaConcorde hN hP,hu,ht,conserva (primeraConcorde hN hP) hc ?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n hn h₀ p
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact (hn (atomoCeldaV p)).2.2

def directa (X : Cortes) : Valor := fun n p =>
  let x := pCel n p
  let y := primeraCelda X n p
  celdaDosV x (x*y) 0 (aCel n p) (bCel n p) - 3*(x*(y+3*x))^2

theorem parteConcorde : Concorde (directa restoGram) := by
  obtain ⟨x,u,t,r⟩ := concordancia
  unfold Concorde at *
  let c := cte Prueba
  have y := x.por r
  have z := c 0
  have w := x.por (r.mas ((c 3).por x))
  have t1 := (c (5/2)).por ((x.por z).mas (y.pot 2))
  have t2 := ((c 41).por (x.pot 2)).por y
  have t3 := (c (257/4)).por (x.pot 4)
  have t4 := ((((c 3).por x).por y).mas ((c 6).por (x.pot 3))).por u
  have t5 := ((c (1/2)).por (x.pot 2)).por t
  exact ((((t1.mas t2).mas t3).menos t4).mas t5).menos ((c 3).por (w.pot 2))

def primeraMedia (X : Cortes) (n : ℕ) := promedioPlano (directa X n)

theorem limiteDirecto :
    ∃ a D : ℝ, Tendsto (primeraMedia restoGram) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |primeraMedia restoGram n - a| ≤ D/n :=
  limiteConTasa parteConcorde

def indirecta (X : MatV n) (p : PuntoV n) :=
  (5/2)*(pCel n p)^2 * razonDosV X (atomoCeldaV p)

theorem separaCelda (X : Cortes) (p : PuntoV n) :
    segundaCeldaV (X n) (atomoCeldaV p) =
    directa X n p + indirecta (X n) p := by
  have hc : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  simp only [segundaCeldaV,directa,indirecta,primeraCelda,pCel,aCel,bCel,celdaDosV]
  rw [campoJota,if_pos hc]
  ring

theorem separaCubo (X : Cortes) (n : ℕ) :
    cuboSegundoV (X n) =
      primeraMedia X n + (promedioPlano (indirecta (X n)) +
        corrienteV (X n)) := by
  simp only [cuboSegundoV,separaCelda,primeraMedia,promedioPlano,
    sum_add_distrib,add_div,add_assoc]

theorem sustituyeBase :
    Tendsto (fun n : ℕ => segundaBase n - cuboSegundoV (restoGram n)) atTop (𝓝 0) := by
  obtain ⟨D,hd,hD⟩ := controlNucleoV.2
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  have h : Par ReinasDoble.Cubo.Dos (amp restoGram) (amp (corta nucleoV.J 1)) := by
    apply amplifica ht hd
    filter_upwards [hT,hD,eventually_ge_atTop 1] with n hn hr h₁
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
    refine ⟨hn,fun i j => ?_⟩
    have hi := hr i j
    rw [one_div,inv_pow,← div_eq_mul_inv] at hi
    refine hi.trans (div_le_div_of_nonneg_left hd (by positivity) ?_)
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hp
  obtain ⟨C,_,hc⟩ := ReinasDoble.Cubo.precio h
  have h₀ : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => cuboSegundoV (restoGram n) -
      cuboSegundoV (corta nucleoV.J 1 n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₀
    simpa only [Real.norm_eq_abs] using hc
  have he := (h₁.add restoSegunda).neg
  simpa only [add_zero,neg_zero,sub_add_sub_cancel,neg_sub] using he

/-- El operador de la segunda respuesta se puede trasladar al campo inicial
si se conservan los pesos en ambos índices, incluidas las vacantes. -/
theorem traslada {X : MatV n} (hX : ∀ i j, X i j = X j i) :
    (∑ a, masa n a * campoJota n a * razonDosV X a) =
      ∑ a, masa n a * razonUnoV X a * fuenteBrutaV X a := by
  have ht (a b : At n) : transmisionV X a b = transmisionV X b a := by
    rw [transmisionV,transmisionV,inter_comm]
    congr 1
    unfold enlaceV
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hX j i
  have hh : (∑ a, masa n a * campoJota n a *
      (∑ b, transmisionV X a b * (familiaRaiz n 0 b * fuenteBrutaV X b))) =
      ∑ a, masa n a * (∑ b, transmisionV X a b * (familiaRaiz n 0 b * campoJota n b)) *
        fuenteBrutaV X a := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [ht]
    unfold masa
    ring
  conv_lhs => arg 2; ext a; rw [razonDosV,mul_sub]
  conv_rhs => arg 2; ext a; rw [razonUnoV,mul_sub,sub_mul]
  rw [sum_sub_distrib,sum_sub_distrib,hh]

theorem porAtomos (hn : 0<n) (X : MatV n) :
    promedioPlano (indirecta X) =
      (5/6) * (∑ a, masa n a * campoJota n a * razonDosV X a)/(n:ℝ) := by
  let f : VectorR n := fun a => masa n a * campoJota n a * razonDosV X a
  have h : (∑ a, f a) = ∑ a ∈ interiorT n, f a := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : (inc n (raiz n) a).card = 4
    · exact (if_pos ha).symm
    simp [f,ha,campoJota]
  change _ = (5/6) * (∑ a, f a)/(n:ℝ)
  rw [h,sumaCeldasV,promedioPlano,mul_sum,sum_div,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have hc : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  simp only [indirecta,pCel,f,masa,campoJota,if_pos hc]
  have hp : (0:ℝ)<n := by positivity
  field_simp
  ring

theorem simetria (n : ℕ) (i j : LineasD n) : restoGram n i j = restoGram n j i := by
  have hs : (gramCero n)ᵀ = gramCero n := by
    ext a b
    simp only [gramCero,Matrix.transpose_apply,Matrix.of_apply,ReinasTrayecto.corregida,
      ReinasMascara.cruce,and_comm,mul_comm]
  have ht : (restoGram n)ᵀ = restoGram n := by
    rw [restoGram,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_nonsing_inv,hs]
  exact (congrArg (fun X : MatV n => X i j) ht).symm

def presion (X : MatV n) (j : LineasD n) := baseV n j + ∑ k, X j k * baseV n k

theorem comun (X : MatV n) (a : At n) :
    razonUnoV X a = campoJota n a - ∑ i ∈ inc n (raiz n) a, presion X i := by
  have h (b : At n) : enlaceV (1+X) a b = transmisionV X a b := by
    rw [transmisionV,← enlaceUnidadV]
    simp only [enlaceV,Matrix.add_apply,sum_add_distrib]
  have ha : razonUnoV X a =
      campoJota n a - lecturaJ (1+X) (fuenteUno n) a := by
    simp only [razonUnoV,lecturaPorEnlacesV,h,(fuenteJota _).1]
  have hf : fuenteUno n = aporte1 n :=
    funext fun a => (fuenteJota a).1.trans (fuenteJota a).2.symm
  rw [ha,hf,lecturaJ,Matrix.add_mulVec,Matrix.one_mulVec]
  rfl

def enAtomo (X : MatV n) (a : At n) :=
  razonUnoV X a * fuenteBrutaV X a + ∑ i ∈ inc n (raiz n) a, (presion X i)^3

theorem vacante (X : MatV n) (a : At n) (ha : (inc n (raiz n) a).card ≠ 4) :
    enAtomo X a = 0 := by
  have ht : (inc n (raiz n) a).card = 1 := by
    have := (soporte n (raiz n) a).2.1
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp ht
  simp only [enAtomo,fuenteBrutaV,comun,campoJota,if_neg ha]
  simp only [hi,sum_singleton]
  ring

theorem todas (hn : 128 ≤ n) (X : MatV n) :
    (∑ a, masa n a * razonUnoV X a * fuenteBrutaV X a) =
      (∑ p : PuntoV n, masa n (atomoCeldaV p) * enAtomo X (atomoCeldaV p)) -
      ∑ i, (presion X i)^3 := by
  have h (i : LineasD n) : (∑ a ∈ vecinosM n i, familiaRaiz n 0 a) = 1 :=
    (perfilOrigen hn).eq i (mem_univ _)
  have hh := incidenciaV (fun i => (presion X i)^3) (familiaRaiz n 0)
  simp only [h,mul_one] at hh
  let f : VectorR n := fun a => masa n a * enAtomo X a
  have hu : (∑ a ∈ interiorT n, f a) = ∑ a, f a := by
    rw [interiorT,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : (inc n (raiz n) a).card = 4
    · exact if_pos ha
    rw [if_neg ha]
    simp only [f,vacante X a ha,mul_zero]
  change _ = (∑ p : PuntoV n, f (atomoCeldaV p)) - ∑ i, (presion X i)^3
  rw [← sumaCeldasV f,hu,hh,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold f enAtomo masa
  ring

open ReinasFirmada MeasureTheory
open ReinasFirmada.Doble (carga Jm bruto leeTabla tabla)

def comparable (N : Nucleo Linea ReinasL2.Espacio) : Prop :=
  ∃ T D : ℝ, 0 ≤ T ∧ 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
    Entradas (restoGram n) (T/n) ∧
    Entradas (restoGram n - muestraJ N.J n) (D/(n:ℝ)^2)

theorem aproximaPresion (hN : nucleoFisicoJ P N) (hP : Plano P) (hc : comparable N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (i : LineasD n),
      |presion (restoGram n) i - 3*carga P N (lineaFis (lineasHojas hn i))| ≤ K/n := by
  obtain ⟨B,hb,h⟩ := margenFisico hN hP
  obtain ⟨T,D,ht,hd,hx⟩ := hc
  obtain ⟨A,ha,hA⟩ := cotaAreas hN.choose
  obtain ⟨L,hl,hL⟩ := bruto hN
  refine ⟨3*(B+6*T*B+6*D*A+L),by positivity,?_⟩
  filter_upwards [h,hx,eventually_ge_atTop 1] with n hr he h₁ hn i
  let X := restoGram n
  let Y := muestraJ N.J n
  let z := lineaFis (lineasHojas hn i)
  let f := ReinasMetas.Malla.margen (tablaRaiz n)
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have hq := zero_lt_one.trans_le hp
  have hv (j : LineasD n) : |f j - areas P j| ≤ B/n :=
    (hr j).trans (div_le_div_of_nonneg_left hb hq (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)))
  have h₀ := hv i
  have hu := costeLinea (filasPerfil hn ht he.1) (by positivity) hv i
  have hf : Entradas (X-Y) ((D/n)/n) := by
    rw [div_div,← sq]
    exact he.2
  have hδ : |(∑ j, X i j * areas P j) - ∑ j, Y i j * areas P j| ≤ 6*(D/n)*A := by
    have hw := costeLinea (filasPerfil hn (by positivity) hf) ha
      (m:=areas P) (t:=fun _ => 0) (fun j => by simpa using hA n hn j) i
    simpa only [Matrix.sub_apply,sub_mul,sum_sub_distrib,mul_zero,sum_const_zero,sub_zero] using hw
  have hw : |(∑ j, Y i j * areas P j) - potencial P N z| ≤ L*(1/(n:ℝ)) := by
    have hi := hL hn (lineasHojas hn i)
    rw [leeTabla] at hi
    have hy : tabla hn (Jm N hn) = Y := by
      simp only [Y,muestraJ,dif_pos hn,tabla,Jm]
    rw [hy] at hi
    exact hi
  have ht' : presion X i - 3*carga P N z = 3*((f i - areas P i) +
      ((∑ j, X i j*f j) - ∑ j, X i j*areas P j) +
      ((∑ j, X i j*areas P j) - ∑ j, Y i j*areas P j) +
      ((∑ j, Y i j*areas P j) - potencial P N z)) := by
    unfold presion ReinasFirmada.Doble.carga z f
    rw [areaCodigoHoja]
    simp_rw [porLinea hn]
    rw [show (∑ j, X i j * (3 * ReinasMetas.Malla.margen (tablaRaiz n) j)) =
        3 * ∑ j, X i j * ReinasMetas.Malla.margen (tablaRaiz n) j from by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring]
    ring
  change |presion X i - 3*carga P N z| ≤ _
  rw [ht',abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have h₁' := (abs_add_le _ _).trans (add_le_add h₀ hu)
  have h₂ := (abs_add_le _ _).trans (add_le_add h₁' hδ)
  have h₃ := (abs_add_le _ _).trans (add_le_add h₂ hw)
  exact (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)

def cargaCara (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (i : Fin 4) : Valor :=
  fun _ p => carga P N (ReinasEnergia.caras p.1 p.2 i)

def presionCara (i : Fin 4) : Valor :=
  fun n p => presion (restoGram n) (caraFisicaV (Nat.zero_lt_of_lt p.1.isLt) p i)

theorem cargaCaraConcorde (hN : nucleoFisicoJ P N) (i : Fin 4) :
    Concorde (cargaCara P N i) := by
  obtain ⟨B,hb,_,hB,h⟩ := controlesCarga hN
  refine deVecinas ⟨B,hb,Eventually.of_forall fun _ _ => hB _⟩ ⟨6*B,by positivity,?_⟩
  intro n m x y hxy
  let k := (ReinasEnergia.caras x.1 x.2 i).1
  have hc := h k _ _ (domPuntoHoja k (geoMedio x.1) (geoMedio x.2))
    (domPuntoHoja k (geoMedio y.1) (geoMedio y.2))
  have he : |carga P N (centroHoja y k) - carga P N (centroHoja x k)| ≤ 6*B/(n:ℝ) :=
    hc.trans ((mul_le_mul_of_nonneg_left
      ((distanciaPuntoHoja k _ _ _ _).trans (add_le_add hxy.2.1 hxy.2.2)) hb).trans_eq (by ring))
  unfold k at he
  rw [centroCara x i,hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hxy.1) i,centroCara y i] at he
  exact he

theorem presionConcorde (i : Fin 4) : Concorde (presionCara i) := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  obtain ⟨K,hk,hK⟩ := aproximaPresion hN hP hc
  have hh : Concorde (fun n x => 3*cargaCara P N i n x) := by
    have hl := cargaCaraConcorde hN i
    unfold Concorde at hl ⊢
    exact (cte Prueba 3).por hl
  apply conserva hh hk
  filter_upwards [hK,eventually_gt_atTop 0] with n hn h₀ p
  rw [presionCara,cargaCara,← fotoCeldaV h₀]
  exact hn h₀ _

def corregido : Valor := fun n p => pCel n p * enAtomo (restoGram n) (atomoCeldaV p)

theorem correccionConcorde : Concorde corregido := by
  obtain ⟨x,_,_,r⟩ := concordancia
  have su := sumaFija univ (fun i n p => (presionCara i n p)^3)
    (fun i => by have hi := presionConcorde i; unfold Concorde at hi ⊢;exact hi.pot 3)
  have hs {m : ℕ} (p : PuntoV m) : (∑ i, (presionCara i m p)^3) =
      ∑ i ∈ inc m (raiz m) (atomoCeldaV p), (presion (restoGram m) i)^3 :=
    (sumaCarasV (Nat.zero_lt_of_lt p.1.isLt) p (fun j => (presion (restoGram m) j)^3)).symm
  have he {m : ℕ} (p : PuntoV m) : campoJota m (atomoCeldaV p) = 3*pCel m p :=
    if_pos ((soporte m (raiz m) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩)
  unfold Concorde at su x r ⊢
  let g := (cte Prueba 3).por x
  have f := ((r.pot 2).mas (((cte Prueba 2).por g).por r)).mas ((g.pot 2).entre 3)
  apply (x.por ((r.por f).mas su)).igual
  filter_upwards with n i
  simp only [hs,corregido,enAtomo,fuenteBrutaV,he,primeraCelda,eq_self,and_self]

def lineasCubicas (n : ℕ) : ℝ := (∑ i, (presion (restoGram n) i)^3)/(n:ℝ)

def valor (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (x : Linea) := 3*carga P N x

def muestra (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (n : ℕ) (i : LineasD n) :=
  if hn : 0<n then valor P N (lineaFis (lineasHojas hn i)) else 0

theorem controlValor (hN : nucleoFisicoJ P N) :
    ∃ B : ℝ, 0 ≤ B ∧ Measurable (valor P N) ∧
      (∀ x, |valor P N x| ≤ B) ∧ ∀ i s t, Dom i s → Dom i t →
        |valor P N (i,t) - valor P N (i,s)| ≤ B*|t-s| := by
  obtain ⟨B,hb,hm,hw,h⟩ := controlesCarga hN
  refine ⟨3*B,by positivity,measurable_const.mul hm,?_,?_⟩
  · intro x
    rw [valor,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_mul_of_nonneg_left (hw x) (by norm_num)
  intro i s t hs ht
  rw [valor,valor,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i s t hs ht) (by norm_num)

theorem parLineas (hN : nucleoFisicoJ P N) (hP : Plano P) (hc : comparable N) :
    Par LineasD (fun n => presion (restoGram n)) (muestra P N) := by
  obtain ⟨K,hk,hK⟩ := aproximaPresion hN hP hc
  obtain ⟨B,hb,_,hw,_⟩ := controlValor hN
  refine ⟨K+B,by positivity,?_⟩
  filter_upwards [hK,eventually_ge_atTop 1] with n hx hn i
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  have ht : 0<n := hn
  rw [muestra,dif_pos ht]
  have ha := hw (lineaFis (lineasHojas ht i))
  have he := hx ht i
  refine ⟨?_,ha.trans (le_add_of_nonneg_left hk),?_⟩
  · rw [add_comm K B]
    have ht' := abs_add_le (presion (restoGram n) i - valor P N (lineaFis (lineasHojas ht i)))
      (valor P N (lineaFis (lineasHojas ht i)))
    rw [sub_add_cancel,add_comm] at ht'
    exact ht'.trans (add_le_add ha (he.trans (div_le_self hk hp)))
  · rw [mul_comm]
    exact ((le_div_iff₀ (zero_lt_one.trans_le hp)).mp he).trans (le_add_of_nonneg_right hb)

def lecturaLineas (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (n : ℕ) :=
  (∑ i, (muestra P N n i)^3)/(n:ℝ)

theorem errorLineas (hN : nucleoFisicoJ P N) (hP : Plano P) (hc : comparable N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      |lineasCubicas n - lecturaLineas P N n| ≤ D/n := by
  obtain ⟨C,hc',hC⟩ := (parLineas hN hP hc).pot 3
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n ht hn
  have hp : (0:ℝ) < n := by positivity
  have hk : (Fintype.card (LineasD n) : ℝ) ≤ 6*n := by
    change (Fintype.card (Fin (raiz n).card) : ℝ) ≤ _
    rw [Fintype.card_fin,cuentaRaiz hn]
    exact_mod_cast Nat.sub_le (6*n) 2
  rw [lineasCubicas,lecturaLineas,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hp.le
  have hu (i : LineasD n) : |(presion (restoGram n) i)^3 - (muestra P N n i)^3| ≤ C/n := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (ht i).2.2
  refine (sum_le_sum fun j _ => hu j).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ C/n)).trans_eq (by field_simp; ring)

theorem integralLineas (hN : nucleoFisicoJ P N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      |lecturaLineas P N n - ∫ x, (valor P N x)^3 ∂tab| ≤ D/n := by
  letI : IsFiniteMeasure tab := ReinasL2.finita
  obtain ⟨B,hb,hm,hw,h⟩ := controlValor hN
  let F := fun x => (valor P N x)^3
  have hB (x) : |F x| ≤ B^3 := by
    rw [show F x = (valor P N x)^3 from rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw x) _
  have hi : Integrable F tab :=
    (integrable_const (B^3)).mono' (hm.pow_const (3:ℕ)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact hB x)
  have hd : PorDominio (bordesH (0,0)) (fun j t => F (j,t)) (3*B^3) := by
    intro j a b _ dom _ s hs t ht
    let x := valor P N (j,t)
    let y := valor P N (j,s)
    have hb' : |x^2+x*y+y^2| ≤ 3*B^2 := by
      have hx : |x| ≤ B := hw _
      have hy : |y| ≤ B := hw _
      have hxy := (abs_add_le _ _).trans
        (add_le_add (productoAbsoluto hx hx) (productoAbsoluto hx hy))
      have htot := (abs_add_le _ _).trans (add_le_add hxy (productoAbsoluto hy hy))
      simpa only [sq,show 3* (B*B) = B*B+B*B+B*B by ring] using htot
    change |x^3-y^3| ≤ _
    rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring]
    exact (productoAbsoluto (h j s t (dom s hs) (dom t ht)) hb').trans_eq (by ring)
  refine ⟨12*(3*B^3)+100*B^3,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := reglaHoja hn (0,0) (by positivity) (by positivity) hi hd hB
  rw [← Equiv.sum_comp (lineasHojas hn) (fun j => F (lineaFis j))] at he
  simpa only [lecturaLineas,muestra,dif_pos hn,F,div_eq_inv_mul,mul_one] using he

theorem limiteLineas : ∃ b D : ℝ, Tendsto lineasCubicas atTop (𝓝 b) ∧
    ∀ᶠ n : ℕ in atTop, |lineasCubicas n - b| ≤ D/n := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  obtain ⟨C,_,hC⟩ := errorLineas hN hP hc
  obtain ⟨D,_,hD⟩ := integralLineas hN
  let b := ∫ x, (valor P N x)^3 ∂tab
  have ht : ∀ᶠ n : ℕ in atTop, |lineasCubicas n - b| ≤ (C+D)/n := by
    filter_upwards [hC,hD] with n hx hy
    rw [add_div]
    exact (abs_sub_le _ (lecturaLineas P N n) _).trans (add_le_add hx hy)
  refine ⟨b,C+D,?_,ht⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₀ : Tendsto (fun n : ℕ => (C+D)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using ht) h₀

def localFisico (n : ℕ) := promedioPlano fun p : PuntoV n =>
  segundaCeldaV (restoGram n) (atomoCeldaV p)

theorem indirectaExacta (hn : 128 ≤ n) :
    promedioPlano (indirecta (restoGram n)) =
      5/6 * (promedioPlano (corregido n) - lineasCubicas n) := by
  have hp : 0<n := by omega
  rw [porAtomos hp,traslada (simetria n),todas hn,promedioPlano,lineasCubicas]
  have he : (∑ p : PuntoV n, corregido n p) =
      (n:ℝ) * ∑ p : PuntoV n, masa n (atomoCeldaV p) * enAtomo (restoGram n) (atomoCeldaV p) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by rw [corregido,pCel,masa,mul_assoc]
  rw [he]
  have hh : (0:ℝ)<n := by positivity
  field_simp
  ring

theorem localExacto (hn : 128 ≤ n) :
    localFisico n =
      primeraMedia restoGram n + 5/6 * (promedioPlano (corregido n) - lineasCubicas n) := by
  rw [← indirectaExacta hn]
  simp only [localFisico,primeraMedia,promedioPlano,separaCelda,sum_add_distrib,add_div]

/-- Límite físico de toda la media de casillas de la segunda respuesta.
Incluye la fuente cuadrática, la corrección de vacantes y las diagonales. -/
theorem limiteLocal : ∃ b D : ℝ, Tendsto localFisico atTop (𝓝 b) ∧
    ∀ᶠ n : ℕ in atTop, |localFisico n - b| ≤ D/n := by
  obtain ⟨a,A,ha,hA⟩ := limiteDirecto
  obtain ⟨b,B,hb,hB⟩ := limiteConTasa correccionConcorde
  obtain ⟨c,C,hc,hC⟩ := limiteLineas
  refine ⟨a+5/6*(b-c),A+5/6*(B+C),?_,?_⟩
  · apply (ha.add ((hb.sub hc).const_mul (5/6))).congr'
    filter_upwards [eventually_ge_atTop 128] with n hn
    exact (localExacto hn).symm
  filter_upwards [hA,hB,hC,eventually_ge_atTop 128] with n h₁ h₂ h₃ hn
  rw [localExacto hn,add_sub_add_comm,← mul_sub,sub_sub_sub_comm (promedioPlano (corregido n)),
    add_div,mul_div_assoc,add_div]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/6)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₂ h₃)) (by norm_num)

def exterior (n : ℕ) := ReinasFibras.Malla.contacto n + corrienteV (restoGram n)

theorem resta :
    Tendsto (fun n : ℕ => ReinasFibras.Malla.conjunto n - (exterior n + localFisico n))
      atTop (𝓝 0) := by
  apply sustituyeBase.congr'
  filter_upwards with n
  change segundaBase n - (localFisico n + corrienteV (restoGram n)) = _
  rw [ReinasFibras.Malla.conjunto,exterior]
  ring

theorem reduce : ReinasFibras.Cierre.Interior ↔ ∃ b : ℝ, Tendsto exterior atTop (𝓝 b) := by
  obtain ⟨a,_,ha,_⟩ := limiteLocal
  constructor
  · rintro ⟨b,h⟩
    have hb := (mismaMeta resta).mp h
    refine ⟨b-a,?_⟩
    apply (hb.sub ha).congr'
    filter_upwards with n
    ring
  · rintro ⟨b,h⟩
    exact ⟨b+a,(mismaMeta resta).mpr (h.add ha)⟩

end Trabajo
end
end ReinasTriple.Malla
