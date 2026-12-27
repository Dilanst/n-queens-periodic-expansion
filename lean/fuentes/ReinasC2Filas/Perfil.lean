import ReinasC2Articulo

/-! Ley física del término local de la primera fila de C1.
Se mantienen las respuestas de C0 en el origen y la traza normalizada. -/
namespace ReinasC2Filas.Perfil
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
open ReinasTriple.Malla
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400
variable {n : ℕ} {P : ReinasTaylor.Perfil} {N : Nucleo Linea ReinasL2.Espacio}

def localUno (n : ℕ) : ℝ :=
  mediaFija polUno n + (dFija n (vM n) (wM n)).uno / (4*(n:ℝ))

def porCasilla : Valor := fun n p =>
  celdaUnoV (pCel n p) (pCel n p * primeraCelda restoGram n p) (aCel n p)

theorem respuestaUno (a : At n) : vM n a = familiaRaiz n 0 a * razonUnoV (restoGram n) a := by
  have he : fuenteUno n = fun b => masa n b * campoJota n b :=
    funext fun b => (fuenteJota b).1
  rw [vM,he]
  exact ReinasC2Paso.Exterior.proyeccion (campoJota n) a

theorem formulaLocal (hn : 0 < n) : localUno n = promedioPlano (porCasilla n) := by
  have h := (extraeMarca hn (vM n) (wM n)).trans (casillasUnoV hn (vM n))
  rw [sumaCeldasV] at h
  have he (p : PuntoV n) : (n:ℝ) * vM n (atomoCeldaV p) =
      pCel n p * primeraCelda restoGram n p := by
    rw [respuestaUno,← mul_assoc]
    rfl
  simp only [he] at h
  change (n:ℝ)*mediaFija polUno n + (dFija n (vM n) (wM n)).uno/4 =
    (∑ p, porCasilla n p)/(n:ℝ) at h
  rw [localUno,promedioPlano]
  have hp : (0:ℝ) < n := by positivity
  field_simp at h ⊢
  linear_combination (n:ℝ)*h

theorem concordeLocal : Concorde porCasilla := by
  obtain ⟨x,u,_,r⟩ := concordancia
  unfold Concorde at *
  let c := cte Prueba
  exact ((((c (9/2)).por x).por (x.por r)).mas ((c (27/2)).por (x.pot 3))).menos
    (((c (3/4)).por (x.pot 2)).por u)

theorem limiteLocalUno :
    ∃ a D : ℝ, Tendsto localUno atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |localUno n - a| ≤ D/n := by
  obtain ⟨a,D,ha,hD⟩ := limiteConTasa concordeLocal
  have he : localUno =ᶠ[atTop] fun n => promedioPlano (porCasilla n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn using formulaLocal hn
  refine ⟨a,D,ha.congr' he.symm,?_⟩
  filter_upwards [he,hD] with n hn hd
  rw [hn]
  exact hd

theorem separaUno : ∀ᶠ n : ℕ in atTop,
    estaticaUno n = localUno n + (normalUno n).trace/2 :=
  detFisPos.mono fun _ hd => (filasNormales hd).1

open ReinasFirmada.Doble hiding comun

/-- Error uniforme de la respuesta al muestrear una función fija. -/
def Muestreo (u v : Valor) : Prop :=
  ReinasFirmada.Doble.comun v ∧ ∃ E : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)*E n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p, |u n p - v n p| ≤ E n

variable {u v w z : Valor}

theorem cuadrada (D : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(D/(n:ℝ)^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem Muestreo.cte (a : ℝ) : Muestreo (fun _ _ => a) (fun _ _ => a) :=
  ⟨ReinasFirmada.Doble.comun.fijaC a,fun _ => 0,by
    simp only [mul_zero]
    exact tendsto_const_nhds,Eventually.of_forall fun _ _ => by simp⟩

theorem Muestreo.suma (h : Muestreo u v) (g : Muestreo w z) :
    Muestreo (fun n p => u n p + w n p) (fun n p => v n p + z n p) := by
  obtain ⟨a,E,he,ha⟩ := h
  obtain ⟨b,F,hf,hb⟩ := g
  refine ⟨a.suma b,fun n => E n + F n,by simpa only [mul_add,zero_add] using he.add hf,?_⟩
  filter_upwards [ha,hb] with n hn hm p
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hn p) (hm p))

theorem Muestreo.resta (h : Muestreo u v) (g : Muestreo w z) :
    Muestreo (fun n p => u n p - w n p) (fun n p => v n p - z n p) := by
  obtain ⟨a,E,he,ha⟩ := h
  obtain ⟨b,F,hf,hb⟩ := g
  refine ⟨a.resta b,fun n => E n + F n,by simpa only [mul_add,zero_add] using he.add hf,?_⟩
  filter_upwards [ha,hb] with n hn hm p
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hn p) (hm p))

theorem Muestreo.prod (h : Muestreo u v) (g : Muestreo w z) :
    Muestreo (fun n p => u n p * w n p) (fun n p => v n p * z n p) := by
  obtain ⟨a,E,he,ha⟩ := h
  obtain ⟨b,F,hf,hb⟩ := g
  obtain ⟨A,_,hA⟩ := a.acota
  obtain ⟨B,_,hB⟩ := b.acota
  refine ⟨a.prod b,fun n => E n * (1+B) + A * F n,?_,?_⟩
  · have ht := (he.mul_const (1+B)).add (hf.mul_const A)
    rw [zero_mul,zero_mul,zero_add] at ht
    exact ht.congr fun n => by ring
  have hsmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)*F n < 1 :=
    hf.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ha,hb,hsmall,eventually_ge_atTop 1] with n hn hm ht hk p
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hk
  have hp := hm p
  have hx := (abs_nonneg _).trans hp
  have hy : F n ≤ 1 := (le_mul_of_one_le_left hx hn').trans ht.le
  have hw : |w n p| ≤ 1+B := by
    simpa only [sub_add_cancel] using
      (abs_add_le (w n p-z n p) (z n p)).trans (add_le_add (hp.trans hy) (hB p))
  rw [show u n p*w n p-v n p*z n p =
    (u n p-v n p)*w n p + v n p*(w n p-z n p) by ring]
  exact (abs_add_le _ _).trans
    (add_le_add (productoAbsoluto (hn p) hw) (productoAbsoluto (hA p) hp))


def recoge (f : ℝ → ℝ → ℝ) : Valor := fun _ p => f (medio p.1) (medio p.2)

def baseContinua (P : ReinasTaylor.Perfil) (x y : ℝ) :=
  3 * ∑ i : Fin 4, areaHoja P (puntoHoja (ReinasFirmada.Doble.fija i) x y)

def potencialContinuo (P : ReinasTaylor.Perfil) (N : NucleoL) (x y : ℝ) :=
  ∑ i : Fin 4, potencial P N (puntoHoja (ReinasFirmada.Doble.fija i) x y)

def campoDiscreto : Valor := fun n =>
  ReinasMetas.Malla.accion (restoGram n) (ReinasMetas.Malla.margen (tablaRaiz n))

theorem muestreaBase (hN : nucleoFisicoJ P N) (hP : ReinasTriple.Malla.Plano P) :
    Muestreo aCel (recoge (baseContinua P)) := by
  obtain ⟨B,hb,h⟩ := margenFisico hN hP
  let j := ReinasFirmada.Doble.fija
  let f : Fin 4 → Valor := fun i _ p => areaHoja P (centroHoja p (j i))
  have hf (i : Fin 4) : ReinasFirmada.Doble.comun (f i) := by
    obtain ⟨D,hd,_,hD⟩ := controlesAreaHoja hN.choose
    refine ⟨D,hd,?_⟩
    intro n m p q
    have ht := hD (j i) _ _ (domPuntoHoja (j i) (geoMedio p.1) (geoMedio p.2))
      (domPuntoHoja (j i) (geoMedio q.1) (geoMedio q.2))
    exact ht.trans (mul_le_mul_of_nonneg_left (distanciaPuntoHoja (j i) _ _ _ _) hd)
  refine ⟨(ReinasFirmada.Doble.comun.fijaC 3).prod (sumaComun univ f hf),
    fun n => 12*B/(n:ℝ)^2,cuadrada _,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n ht hn p
  have hs : aCel n p = ∑ i, baseV n (caraFisicaV hn p i) := sumaCarasV hn p (baseV n)
  have he (i : Fin 4) : f i n p = areas P (caraFisicaV hn p i) := by
    rw [← areaCodigoHoja P hn,fotoCeldaV,ambas]
    split
    · rfl
    · exact (ReinasFirmada.areaOtra P _).symm
  change |aCel n p - 3 * ∑ i, f i n p| ≤ _
  rw [hs,mul_sum,← sum_sub_distrib]
  refine (ReinasFirmada.Doble.cuatro (L:=3*(B/(n:ℝ)^2)) ?_).trans_eq (by ring)
  intro i
  rw [he,porLinea hn,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left (ht _) (by norm_num)

/-- La corrección de la inversa deja un retorno por cada cara.
La estimación de fibras elimina los cuatro a la escala de C1. -/
theorem muestreaCampo (hN : nucleoFisicoJ P N) (hP : ReinasTriple.Malla.Plano P)
    {D : ℝ} (hd : 0 ≤ D) (hD : ∀ᶠ n : ℕ in atTop,
      Entradas (restoGram n - cortaPerfilV P N.J n) (D*(1/(n:ℝ))^3)) :
    Muestreo campoDiscreto (recoge (potencialContinuo P N)) := by
  obtain ⟨B,hb,h⟩ := margenFisico hN hP
  obtain ⟨M,hm,hM⟩ := cotaAreas hN.choose
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  obtain ⟨W,_,hW⟩ := conCorreccion hN
  obtain ⟨E,he,hE⟩ := ReinasFibras.Fibra.retornoCelda hN
  have hcent : (fun n (p : PuntoV n) => ReinasFirmada.Doble.centro P N p) =
      recoge (potencialContinuo P N) := by
    funext n p
    simp only [ReinasFirmada.Doble.centro,potencialUnico hN p]
    rfl
  rw [← hcent]
  let C := 24*T*B + 24*D*M + W
  refine ⟨sumaComun univ (fun i _ x => potencial P N (ReinasEnergia.caras x.1 x.2 i)) (comunU hN),
    fun n => C/(n:ℝ)^2 + E n,by simpa only [mul_add,zero_add] using (cuadrada C).add he,?_⟩
  filter_upwards [h,hD,hT,eventually_gt_atTop 0] with n ha hx hy hn p
  have h₁ := costeAccion (filasPerfil hn ht hy) (by positivity : 0 ≤ B/(n:ℝ)^2) ha p
  have hd' : Entradas (restoGram n - cortaPerfilV P N.J n) (D/n/(n:ℝ)^2) := by
    rw [show D/n/(n:ℝ)^2 = D*(1/(n:ℝ))^3 by ring]
    exact hx
  have h₂ := ReinasDoble.Inversa.cotaAccion hn hm (show 0 ≤ D/(n:ℝ) by positivity) (hM n hn) hd' p
  simp only [abrePerfil,ReinasMetas.Malla.accion,Matrix.sub_apply,Matrix.add_apply,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib] at h₂
  have h₃ := hW hn p
  have h₄ := (hE hn).2 p
  have h₅ := (abs_add_le _ _).trans (add_le_add h₃ h₄)
  rw [sub_add_cancel] at h₅
  let X := ReinasMetas.Malla.accion (restoGram n) (areas P) p
  let Y := ReinasMetas.Malla.accion (muestraJ N.J n) (areas P) p +
    ReinasMetas.Malla.accion (incremento P N.J n) (areas P) p
  have h₂' : |X - Y| ≤ 24*(D/n)*M/(n:ℝ) := h₂
  exact (abs_sub_le _ X _).trans ((add_le_add h₁
    ((abs_sub_le _ Y _).trans (add_le_add h₂' h₅))).trans_eq (by unfold C; ring))


def pesoContinuo (P : ReinasTaylor.Perfil) (x y : ℝ) :=
  (P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y))

def primeraContinua (P : ReinasTaylor.Perfil) (N : NucleoL) (x y : ℝ) :=
  3 * pesoContinuo P x y - baseContinua P x y - 3 * potencialContinuo P N x y

def accionContinua (P : ReinasTaylor.Perfil) (N : NucleoL) (x y : ℝ) :=
  celdaUnoV (pesoContinuo P x y) (pesoContinuo P x y * primeraContinua P N x y)
    (baseContinua P x y)

/-- Un solo perfil y una sola inversa para la primera respuesta y la acción. -/
theorem primeraMuestreada :
    ∃ (P : ReinasTaylor.Perfil) (N : NucleoL), nucleoFisicoJ P N ∧
      Muestreo (primeraCelda restoGram) (recoge (primeraContinua P N)) ∧
      Muestreo porCasilla (recoge (accionContinua P N)) := by
  obtain ⟨P,N,a,D,hN,ha,hd,h⟩ := nucleoMuestreadoV
  have hP : ReinasTriple.Malla.Plano P := ⟨a,ha,h.mono fun _ hw => hw.1⟩
  have hw : Muestreo pCel (recoge (pesoContinuo P)) := by
    refine ⟨pesoLipschitz hN.choose,fun n => a/(n:ℝ)^2,cuadrada _,?_⟩
    filter_upwards [h] with n hn p
    rw [pCel,tablaCeldaV]
    exact hn.1 _ _
  have hb := muestreaBase hN hP
  have hz := muestreaCampo hN hP hd (h.mono fun _ hn => hn.2)
  let c := Muestreo.cte
  have hr : Muestreo (primeraCelda restoGram) (recoge (primeraContinua P N)) := by
    have e : primeraCelda restoGram = fun n p =>
        3*pCel n p - aCel n p - 3*campoDiscreto n p := by
      funext n p
      exact primeraFisica (Nat.zero_lt_of_lt p.1.isLt) _ p
    rw [e]
    exact (((c 3).prod hw).resta hb).resta ((c 3).prod hz)
  refine ⟨P,N,hN,hr,?_⟩
  have h₂ := hw.prod hw
  have h₃ := h₂.prod hw
  have ht := ((((c (9/2)).prod hw).prod (hw.prod hr)).suma ((c (27/2)).prod h₃)).resta
    (((c (3/4)).prod h₂).prod hb)
  change Muestreo (fun n p => celdaUnoV (pCel n p)
      (pCel n p * primeraCelda restoGram n p) (aCel n p))
    (fun n p => celdaUnoV (recoge (pesoContinuo P) n p)
      (recoge (pesoContinuo P) n p * recoge (primeraContinua P N) n p)
      (recoge (baseContinua P) n p))
  simpa only [recoge,celdaUnoV,pow_succ,pow_zero,one_mul] using ht


/-- El cambio de malla de la función fija no aporta término de grado uno.
La cota de `primeraMuestreada` conserva la misma cancelación en la fila física. -/
theorem accionPlana : ∃ a : ℝ, ReinasExistencia.Plano localUno a := by
  obtain ⟨a,_,ha,_⟩ := limiteLocalUno
  obtain ⟨P,N,_,_,hc,E,he,hu⟩ := primeraMuestreada
  obtain ⟨K,g,hg,hg'⟩ := extiendeEscalar (accionContinua P N) hc
  let f : ℕ → ℝ := ReinasFirmada.Plano.muestra g
  have hε : Tendsto (fun n : ℕ => (n:ℝ)*(localUno n - f n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hu,eventually_gt_atTop 0] with n hn hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < n),formulaLocal hp]
    have hs : f n = promedioPlano (recoge (accionContinua P N) n) := (hg' n).symm
    rw [hs]
    exact mul_le_mul_of_nonneg_left (cotaPromedioPlano hp hn) (by positivity)
  have ht : Tendsto (fun n : ℕ => localUno n - f n) atTop (𝓝 0) := by
    apply ReinasCoste.fc_plano_tendsto
    rw [ReinasCoste.fc_plano_iff]
    simpa only [sub_zero] using hε
  have hf : Tendsto f atTop (𝓝 a) := (mismaMeta (f:=localUno) (g:=f) ht).mp ha
  let F : ℕ → ℝ := fun n => (n:ℝ)*f n
  have h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a) := by
    apply hf.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold F
    field_simp
  have hd : Tendsto (fun n : ℕ => 2*F n - F (2*n)) atTop (𝓝 0) := by
    have h₀ := (ReinasFirmada.Plano.sinPrimerGrado hg.lipschitzOnWith).const_mul (-2)
    rw [mul_zero] at h₀
    apply h₀.congr'
    filter_upwards with n
    simp only [F,f,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hr := hε.add ((ReinasMetas.Doble.duplicacionIff 0 h).mpr hd)
  rw [zero_add] at hr
  refine ⟨a,(ReinasCoste.fc_plano_iff _ _).mpr ?_⟩
  exact hr.congr fun n => by unfold F; ring

/-- El único dato pendiente de la primera fila es la traza.
La identidad retiene por separado la constante local y el factor 1/2. -/
theorem comparacion :
    ∃ a : ℝ, ReinasExistencia.Plano localUno a ∧ ∀ {t d : ℝ},
      ReinasExistencia.Plano (fun n => (normalUno n).trace/2) t →
      Tendsto estaticaDos atTop (𝓝 d) → ReinasC2Articulo.Comparacion (a+t) d := by
  obtain ⟨a,ha⟩ := accionPlana
  refine ⟨a,ha,?_⟩
  intro t d ht hd
  refine ⟨(ReinasCoste.fc_plano_iff _ _).mpr ?_,hd⟩
  have h := ((ReinasCoste.fc_plano_iff _ _).mp ha).add ((ReinasCoste.fc_plano_iff _ _).mp ht)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [separaUno] with n hn
  rw [hn]
  ring


/-- La segunda respuesta se proyecta con la misma inversa física. -/
theorem respuestaDos (hn : 128 ≤ n) (a : At n) :
    wM n a = familiaRaiz n 0 a * razonDosV (restoGram n) a := by
  have he : fuenteDos n (vM n) = fun b => masa n b * fuenteBrutaV (restoGram n) b := by
    funext b
    have hp : 0 < familiaRaiz n 0 b := (perfilOrigen hn).pos b
    simp only [fuenteDos,respuestaUno,masa,fuenteBrutaV,campoJota]
    split <;> field_simp <;> ring
  rw [wM,he]
  exact ReinasC2Paso.Exterior.proyeccion (fuenteBrutaV (restoGram n)) a

def localDos (n : ℕ) : ℝ :=
  mediaFija polDos n + (dFija n (vM n) (wM n)).dos / (12*(n:ℝ))

def cuadrado : Valor := fun n p =>
  3*(pCel n p * (primeraCelda restoGram n p + 3*pCel n p))^2

/-- Al aislar la traza de la segunda fila se repone el cuadrado local
que ya descuenta la media de la segunda respuesta. -/
theorem formulaSegunda (hn : 128 ≤ n) :
    localDos n = localFisico n + promedioPlano (cuadrado n) := by
  have hp : 0 < n := by omega
  have h := (reunionLocal hp (vM n) (wM n)).trans (casillasDosV hp (vM n) (wM n))
  rw [sumaCeldasV] at h
  refine h.trans ?_
  rw [localFisico,promedioPlano,promedioPlano,← add_div,← sum_add_distrib]
  refine congrArg (fun x : ℝ => x/(n:ℝ)^2) (sum_congr rfl fun p _ => ?_)
  have hc : (inc n (raiz n) (atomoCeldaV p)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  rw [respuestaUno,respuestaDos hn,← mul_assoc,← mul_assoc]
  simp only [segundaCeldaV,cuadrado,primeraCelda,pCel,campoJota,if_pos hc,sub_add_cancel]

theorem accionSegunda : ∃ b : ℝ, Tendsto localDos atTop (𝓝 b) := by
  have hq : Concorde cuadrado := by
    obtain ⟨x,_,_,r⟩ := concordancia
    unfold Concorde at *
    have c := cte Prueba 3
    exact c.por ((x.por (r.mas (c.por x))).pot 2)
  obtain ⟨a,_,ha,_⟩ := ReinasTriple.Malla.limiteLocal
  obtain ⟨b,_,hb,_⟩ := limiteConTasa hq
  refine ⟨a+b,(ha.add hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 128] with n hn using (formulaSegunda hn).symm


def trazaDos (n : ℕ) : ℝ :=
  ((normalDos n).trace - (normalUno n * normalUno n).trace)/4

/-- Las acciones quedan descargadas incondicionalmente. Las dos entradas
de la comparación son ahora las trazas del determinante normalizado. -/
theorem desdeTrazas :
    ∃ a b : ℝ, ReinasExistencia.Plano localUno a ∧ Tendsto localDos atTop (𝓝 b) ∧
      ∀ {s t : ℝ}, ReinasExistencia.Plano (fun n => (normalUno n).trace/2) s →
        Tendsto trazaDos atTop (𝓝 t) → ReinasC2Articulo.Comparacion (a+s) (b+t) := by
  obtain ⟨a,ha,h₁⟩ := comparacion
  obtain ⟨b,hb⟩ := accionSegunda
  refine ⟨a,b,ha,hb,?_⟩
  intro s t hs ht
  apply h₁ hs
  apply (hb.add ht).congr'
  filter_upwards [detFisPos] with n hd
  exact (filasNormales hd).2.symm

end
end ReinasC2Filas.Perfil
