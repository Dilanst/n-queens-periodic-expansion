import ReinasC2Conjunto.MallaDos

/-! El refinamiento se compara una vez hecha la suma con signo.
Las constantes que salen de las trazas se recuperan con su signo. -/
namespace ReinasC2Conjunto.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente
open ReinasInserta hiding pares
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Radios.Bandas
open ReinasC2Comparacion (fijo)
open ReinasC2Comparacion.Variacion (fijas contactoExacto mediaContacto precioFijo)
open ReinasC2Campo.Malla (residual)
open ReinasFibras.Malla (conjunto)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200


def Refina (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → |u (p*n) - u n| < ε

variable {u : ℕ → ℝ}

theorem cauchy : Refina u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((h (ε/2) (by linarith)).and (eventually_gt_atTop 0))
    refine ⟨N,?_⟩
    intro n hn m hm
    have a := (hN n hn).1 m (hN m hm).2
    have b := (hN m hm).1 n (hN n hn).2
    rw [Nat.mul_comm n m] at b
    rw [Real.dist_eq]
    refine (abs_sub_le _ (u (m*n)) _).trans_lt ?_
    rw [abs_sub_comm (u n)]
    linarith
  intro h ε he
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  rw [← Real.dist_eq]
  exact hN (p*n) (hn.trans (Nat.le_mul_of_pos_left n hp)) n hn

theorem refinaIff : Refina u ↔ ∃ b : ℝ, Tendsto u atTop (𝓝 b) := by
  rw [cauchy]
  exact ⟨cauchySeq_tendsto_of_complete,fun ⟨_,h⟩ => h.cauchySeq⟩

theorem conConjunto (hf : FilaCuarta 3) (hl : LlegaTres 2) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (b+corrDos) ↔
      Tendsto conjunto atTop (𝓝 b) :=
  ((ReinasRefina.Cierre.identifica hf hl b).trans
    (ReinasFirmada.Cierre.segundoInterior b)).trans (ReinasFibras.Malla.reduce b)

theorem porConjunto (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Refina conjunto := by
  rw [refinaIff,ReinasFirmada.Cierre.reduccionFisica hf hl]
  exact exists_congr ReinasFibras.Malla.reduce

/-- Se usa la misma elección en todos los refinamientos. El núcleo en
la discrepancia sigue siendo el del contacto original. -/
def saldo (n : ℕ) :=
  ReinasC2Comparacion.Variacion.defecto n - promedioPlano (fijas fijo n)

def Pendiente : Prop := Refina saldo

theorem conjuntoExacto {n : ℕ} (hn : 0<n) :
    ReinasFibras.Malla.conjunto n = ReinasC2Comparacion.Variacion.defecto n + segundaBase n := by
  rw [ReinasFibras.Malla.conjunto,contactoExacto hn,ReinasC2Comparacion.Variacion.defecto,dif_pos hn]

theorem costeResidual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |residual n - saldo n| ≤ C/n := by
  have h := ReinasTriple.Malla.fisicas.choose_spec.choose_spec
  obtain ⟨C,hC,e⟩ := precioFijo h.1 h.2.2
  refine ⟨C,hC,?_⟩
  filter_upwards [e,casi,eventually_gt_atTop 0] with n he heq hn
  have hh := cotaPromedioPlano hn (g:=reunido n)
    (f:=fun q => contactoFis n q - fijas fijo n q) he
  rw [heq,saldo,← mediaContacto hn]
  simpa only [promedioPlano,sum_sub_distrib,sub_div] using hh

theorem cambiaSaldo : Tendsto (fun n => residual n - saldo n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := costeResidual
  have hz : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hz
  simpa only [Real.norm_eq_abs] using h

/-- La suma local y la simple entran sumando. Las cuatro piezas ya
integradas de las trazas se restan con el divisor común. -/
def correccion : ℝ :=
  ReinasTriple.Malla.limiteLocal.choose + ReinasC2Paso.Exterior.limiteSimple.choose -
    (ReinasC2Avance.Traza.limiteEjes.choose +
     ReinasC2Gamma.Diagonal.limiteDiagonales.choose +
     ReinasC2Campo.Malla.limiteEnlace.choose +
     ReinasC2Campo.Malla.limiteTrazaD.choose)/4

theorem retira :
    Tendsto (fun n => ReinasFibras.Malla.conjunto n - saldo n) atTop (𝓝 correccion) := by
  have hl := ReinasTriple.Malla.limiteLocal.choose_spec.choose_spec.1
  have hs := ReinasC2Paso.Exterior.limiteSimple.choose_spec.choose_spec.1
  have he := ReinasC2Avance.Traza.limiteEjes.choose_spec.choose_spec.1
  have hg := ReinasC2Gamma.Diagonal.limiteDiagonales.choose_spec.choose_spec.1
  have ha := ReinasC2Campo.Malla.limiteEnlace.choose_spec.choose_spec.1
  have hd := ReinasC2Campo.Malla.limiteTrazaD.choose_spec.choose_spec.1
  have h := (((hl.add hs).sub ((((he.add hg).add ha).add hd).div_const 4)).add
    ReinasTriple.Malla.resta).add cambiaSaldo
  rw [add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hdet
  have hp : 0<n := by omega
  rw [ReinasC2Paso.Exterior.exacta hn hdet,ReinasC2Avance.Traza.quitaEjes hp,
    ReinasC2Gamma.Diagonal.quitaDiagonales hp,ReinasC2Campo.Malla.quitaEnlace,
    ReinasC2Campo.Malla.quitaD]
  ring

theorem reconstituye (r : ℝ) :
    Tendsto conjunto atTop (𝓝 (r+correccion)) ↔ Tendsto saldo atTop (𝓝 r) := by
  constructor
  · intro h
    have hh := h.sub retira
    rw [add_sub_cancel_right] at hh
    exact hh.congr' (Eventually.of_forall (fun n => by ring))
  intro h
  exact (h.add retira).congr' (Eventually.of_forall (fun n => by ring))

theorem valor (hf : FilaCuarta 3) (hl : LlegaTres 2) (r : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (r+correccion+corrDos) ↔
      Tendsto saldo atTop (𝓝 r) :=
  (conConjunto hf hl _).trans (reconstituye r)

theorem refinaConjunto : Refina conjunto ↔ Pendiente := by
  rw [Pendiente,refinaIff,refinaIff]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b-correccion,(reconstituye _).mp (by rw [sub_add_cancel]; exact h)⟩
  rintro ⟨r,h⟩
  exact ⟨_,(reconstituye r).mpr h⟩

theorem objetivo (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Pendiente :=
  (porConjunto hf hl).trans refinaConjunto

/-- Un error de orden inverso basta también para las diferencias entre
una malla y todos sus refinamientos. -/
def Tasa (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f n - a| ≤ C/n

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem Tasa.suma (hf : Tasa f a) (hg : Tasa g b) :
    Tasa (fun n => f n + g n) (a+b) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n h k
  rw [add_sub_add_comm,add_div]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Tasa.resta (hf : Tasa f a) (hg : Tasa g b) :
    Tasa (fun n => f n - g n) (a-b) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n h k
  rw [sub_sub_sub_comm,add_div]
  exact (abs_sub _ _).trans (add_le_add h k)

theorem Tasa.cuarto (hf : Tasa f a) : Tasa (fun n => f n / 4) (a/4) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C/4,?_⟩
  filter_upwards [hC] with n h
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

theorem Tasa.refinamientos (hf : Tasa f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → |f (p*n) - f n| ≤ C/n := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  refine ⟨|C|+|C|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp p h
  have he := Nat.le_mul_of_pos_left n h
  have u := (hN (p*n) (hn.trans he)).trans
    (div_le_div_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
  have v := (hN n hn).trans (div_le_div_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
  rw [add_div]
  refine (abs_sub_le _ a _).trans (add_le_add ?_ ((abs_sub_comm a _).le.trans v))
  exact u.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast he))

theorem tasaBase :
    Tasa (fun n => segundaBase n - cuboSegundoV (restoGram n)) 0 := by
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
  obtain ⟨B,_,hb⟩ := ReinasDoble.Reduccion.simplifica.choose_spec.choose_spec.2
  refine ⟨C+B,?_⟩
  filter_upwards [hc,hb] with n u v
  rw [sub_zero,abs_sub_comm,add_div]
  exact (abs_sub_le _ (cuboSegundoV (corta nucleoV.J 1 n)) _).trans (add_le_add u v)

theorem tasaRetirada :
    Tasa (fun n => ReinasFibras.Malla.conjunto n - saldo n) correccion := by
  have aux {f : ℕ → ℝ} {a : ℝ}
      (h : ∃ D : ℝ, Tendsto f atTop (𝓝 a) ∧ ∀ᶠ n : ℕ in atTop, |f n-a| ≤ D/n) :
      Tasa f a := ⟨h.choose,h.choose_spec.2⟩
  have hl := aux ReinasTriple.Malla.limiteLocal.choose_spec
  have hs := aux ReinasC2Paso.Exterior.limiteSimple.choose_spec
  have he := aux ReinasC2Avance.Traza.limiteEjes.choose_spec
  have hg := aux ReinasC2Gamma.Diagonal.limiteDiagonales.choose_spec
  have ha := aux ReinasC2Campo.Malla.limiteEnlace.choose_spec
  have hd := aux ReinasC2Campo.Malla.limiteTrazaD.choose_spec
  have hr : Tasa (fun n => residual n - saldo n) 0 := by
    obtain ⟨C,_,h⟩ := costeResidual
    exact ⟨C,by simpa only [sub_zero] using h⟩
  have h := (((hl.suma hs).resta (((he.suma hg).suma ha).suma hd).cuarto).suma
    tasaBase).suma hr
  rw [add_zero,add_zero] at h
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_ge_atTop 128,detFisPos] with n h hn hdet
  have hp : 0<n := by omega
  have eq : segundaBase n - cuboSegundoV (restoGram n) =
      ReinasFibras.Malla.conjunto n - (ReinasTriple.Malla.exterior n + localFisico n) := by
    change segundaBase n - (localFisico n + corrienteV (restoGram n)) = _
    rw [ReinasFibras.Malla.conjunto,ReinasTriple.Malla.exterior]
    ring
  rw [eq,ReinasC2Paso.Exterior.exacta hn hdet,ReinasC2Avance.Traza.quitaEjes hp,
    ReinasC2Gamma.Diagonal.quitaDiagonales hp,ReinasC2Campo.Malla.quitaEnlace,
    ReinasC2Campo.Malla.quitaD] at h
  unfold correccion
  convert h using 2
  ring

theorem precioRefinamientos :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
      |(ReinasFibras.Malla.conjunto (p*n) - ReinasFibras.Malla.conjunto n) -
        (saldo (p*n) - saldo n)| ≤ C/n := by
  obtain ⟨C,hc,h⟩ := tasaRetirada.refinamientos
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn p hp
  rw [sub_sub_sub_comm]
  exact hn p hp

/-! La columna corregida tiene una discrepancia interior adicional.
Se mantiene dentro de la misma integral que el cuadrado principal. -/
open ReinasFirmada.Doble (columna centro)
open ReinasC2Comparacion.Variacion (integranda seccion)

variable {n : ℕ} {P : Perfil} {N : NucleoL}

def interiorPar (N : NucleoL) (hn : 0<n) (i : Etiqueta n hn) (z : Linea) :=
  discrepancia hn (parContinuo N z (lineaFis i))

theorem columnaExacta (hN : nucleoFisicoJ P N) (hn : 0<n) (i : Etiqueta n hn) (z : Linea) :
    columna N hn i z = -(N.J z (lineaFis i) + interiorPar N hn i z) := by
  have hs (k : Etiqueta n hn) :
      N.J (lineaFis i) (lineaFis k) * N.H (lineaFis k) z =
      parContinuo N z (lineaFis i) (lineaFis k) := by
    rw [parContinuo,N.simH (lineaFis k) z,
      ((ReinasGanancia.caras N (ReinasFirmada.seccionesPotencial hN)).2.2.2 (lineaFis i) (lineaFis k)).1,
      mul_comm]
  rw [columna,interiorPar,discrepancia,(integralPar hN z (lineaFis i)).2,N.simH (lineaFis i) z]
  simp_rw [hs]
  ring

/-- B y E se leen sobre el mismo punto z. Los sumandos del último
producto llevan el mismo índice de cara. -/
def cuadrado (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) (z : Linea) :=
  let t := fun i : Fin 4 => lineasHojas hn (caraFisicaV hn p i)
  let B := fun i => N.J z (lineaFis (t i))
  let E := fun i => interiorPar N hn (t i) z
  let w := pesoV P n p
  let u := 3*w^2 - 3/2*w*(areaV P n p + centro P N p)
  u * ((∑ i, B i)^2 + (∑ i, E i)*(∑ i, B i)) +
    (3/2*w^2-u) * ∑ i, (B i ^ 2 + E i * B i)

theorem seccionExacta (hN : nucleoFisicoJ P N) (hn : 0<n) (p : PuntoV n) (z : Linea) :
    seccion P N hn p z = -cuadrado P N hn p z := by
  simp only [ReinasC2Comparacion.Variacion.seccion,cuadrado,columnaExacta hN,sum_neg_distrib,neg_mul,
    sum_add_distrib,add_mul,pow_two]
  ring

theorem primeraVariacion (hn : 0<n) :
    ReinasC2Comparacion.Variacion.defecto n = -(n:ℝ) *
      discrepancia hn (fun z =>
        promedioPlano (fun p => cuadrado perfilIntegradoC nucleoIntegradoC hn p z)) := by
  have he : integranda hn = fun z =>
      -promedioPlano (fun p => cuadrado perfilIntegradoC nucleoIntegradoC hn p z) := by
    funext z
    simp only [integranda,seccionExacta fisicoIntegradoC,promedioPlano,sum_neg_distrib,neg_div]
  rw [ReinasC2Comparacion.Variacion.defecto,dif_pos hn,he]
  simp only [discrepancia,MeasureTheory.integral_neg,sum_neg_distrib]
  ring

/-- Después de quitar también la parte regular de las dos trazas
libres, se conserva la tasa del error total de la sustitución. -/
theorem tasaCruces :
    Tasa (fun n => ReinasFibras.Malla.conjunto n - saldoCruces n)
      (correccion - limiteLisa.choose/4) := by
  have h : Tasa lisaMedia limiteLisa.choose :=
    ⟨limiteLisa.choose_spec.choose,limiteLisa.choose_spec.choose_spec.2⟩
  obtain ⟨C,hC⟩ := tasaRetirada.resta h.cuarto
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  have he : ReinasFibras.Malla.conjunto n - saldoCruces n =
      (ReinasFibras.Malla.conjunto n - saldo n) - lisaMedia n/4 := by
    rw [saldo,saldoExacto]
    ring
  rw [he]
  exact hn

theorem precioCruces :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p →
      |(ReinasFibras.Malla.conjunto (p*n) - ReinasFibras.Malla.conjunto n) -
        (saldoCruces (p*n) - saldoCruces n)| ≤ C/n := by
  obtain ⟨C,hc,h⟩ := tasaCruces.refinamientos
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn p hp
  rw [sub_sub_sub_comm]
  exact hn p hp

theorem valorCruces (hf : FilaCuarta 3) (hl : LlegaTres 2) (r : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno)
      (r-limiteLisa.choose/4+correccion+corrDos) ↔ Tendsto saldoCruces atTop (𝓝 r) :=
  (valor hf hl (r-limiteLisa.choose/4)).trans (conCruces r)

theorem objetivoCruces (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Refina saldoCruces := by
  rw [objetivo hf hl,Pendiente,refinaIff,refinaIff]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s+limiteLisa.choose/4,(conCruces (s+limiteLisa.choose/4)).mp ?_⟩
    rw [add_sub_cancel_right]
    exact hs
  rintro ⟨r,hr⟩
  exact ⟨_,(conCruces r).mpr hr⟩

end
end ReinasC2Conjunto.Malla

