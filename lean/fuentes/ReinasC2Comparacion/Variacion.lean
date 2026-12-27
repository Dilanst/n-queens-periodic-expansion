import ReinasC2Soportes

/-! Contacto sin el retorno y cambio de núcleo en las tres trazas restantes. -/
namespace ReinasC2Comparacion.Variacion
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
open ReinasC2Campo.Malla (pesoCorte pesoCC)
open ReinasC2Radios.Bandas
open ReinasFirmada.Doble (centro columna muestrario parColumna desplaza)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3100

variable {n : ℕ} {P : Perfil} {N : NucleoL}

/-- En la variable continua queda un producto de dos sumas y una corrección
diagonal. Las cuatro caras usan la misma variable de integración. -/
def seccion (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) (z : Linea) :=
  let a := fun i : Fin 4 => columna N hn (lineasHojas hn (caraFisicaV hn p i)) z
  let b := fun i : Fin 4 => N.J z (lineaFis (lineasHojas hn (caraFisicaV hn p i)))
  let w := pesoV P n p
  let u := 3*w^2 - 3/2*w*(areaV P n p + centro P N p)
  u * ((∑ i, a i)*(∑ j, b j)) + (3/2*w^2-u) * ∑ i, a i*b i

theorem separa (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) (z : Linea) :
    desplaza P N (muestrario N hn z) (fun _ => 0) p = seccion P N hn p z := by
  let a := fun i : Fin 4 => columna N hn (lineasHojas hn (caraFisicaV hn p i)) z
  let b := fun i : Fin 4 => N.J z (lineaFis (lineasHojas hn (caraFisicaV hn p i)))
  have hp : (0:ℝ)<n := by positivity
  have he : entradaEscaladaV (muestrario N hn z) p p = (∑ i, a i)*(∑ j, b j) := by
    rw [entradaEscaladaV,enlaceCarasV hn,sum_mul]
    simp only [mul_sum,muestrario,Matrix.of_apply,← mul_assoc,
      mul_one_div,div_self hp.ne',one_mul,a,b]
  have hd : diagonalEscaladaV (muestrario N hn z) p = ∑ i, a i*b i := by
    rw [diagonalEscaladaV,diagonalLeidaV,sumaCarasV hn]
    simp only [mul_sum,muestrario,Matrix.of_apply,← mul_assoc,
      mul_one_div,div_self hp.ne',one_mul,a,b]
  simp only [ReinasFirmada.Doble.desplaza,he,hd,seccion,a,b,mul_zero,sub_zero]
  ring

theorem errorCelda (hN : nucleoFisicoJ P N) (hn : 0<n) (p : PuntoV n) :
    EsError hn (ReinasFibras.Malla.lectura P N hn p) (seccion P N hn p) := by
  let S := soportePuntoV p
  let Y := ReinasDoble.Inversa.incremento P N.J n
  have hY (i j : LineasD n) : EsError hn (Y i j)
      (fun z => muestrario N hn z i j) := by
    simpa only [Y,integrando,muestrario,Matrix.of_apply,parColumna] using errorMatriz hN hn i j
  have he : EsError hn (entradaEscaladaV Y p p)
      (fun z => entradaEscaladaV (muestrario N hn z) p p) :=
    (errorSuma S (fun i => errorSuma S (hY i))).izq (n:ℝ)
  have hd : EsError hn (diagonalEscaladaV Y p)
      (fun z => diagonalEscaladaV (muestrario N hn z) p) :=
    (errorSuma S (fun i => hY i i)).izq (n:ℝ)
  let w := pesoV P n p
  have ht := ((he.menos hd).izq (3/2)).der w
  have hs := ((he.izq 3).menos (hd.izq (3/2))).der (w^2)
  rw [← ReinasFibras.Malla.dosLecturas,← show
    (fun z => desplaza P N (muestrario N hn z) (fun _ => 0) p) = seccion P N hn p from
      funext (separa P N hn p)]
  simp only [ReinasFibras.Malla.conserva,ReinasFirmada.Doble.desplaza,mul_zero,sub_zero]
  exact hs.menos (ht.der (areaV P n p + centro P N p))

def integranda (hn : 0<n) (z : Linea) :=
  promedioPlano fun p => seccion perfilIntegradoC nucleoIntegradoC hn p z

theorem contactoExacto (hn : 0<n) :
    ReinasFibras.Malla.contacto n = (n:ℝ)*discrepancia hn (integranda hn) := by
  rw [ReinasFibras.Malla.contacto,dif_pos hn]
  exact congrArg (fun x : ℝ => (n:ℝ)*x)
    ((errorSuma univ (errorCelda fisicoIntegradoC hn)).divide ((n:ℝ)^2)).2

/-! Se cambia sólo la matriz de las tres lecturas. Los pesos con signo de K
y la diagonal de la inserción se mantienen físicos. -/
variable {X Y : MatV n} {A B T D : ℝ}

theorem dosEntradas (hx : Entradas X (T/(n:ℝ))) (hy : Entradas Y (T/(n:ℝ)))
    (hd : Entradas (X-Y) (D/(n:ℝ)^2)) (i j k l : LineasD n) :
    |X i j * X k l - Y i j * Y k l| ≤ (2*D*T)/(n:ℝ)^3 := by
  rw [show X i j * X k l - Y i j * Y k l =
    (X-Y) i j * X k l + Y i j * (X-Y) k l by simp only [Matrix.sub_apply]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (productoAbsoluto (hd i j) (hx k l))
    (productoAbsoluto (hy i j) (hd k l))).trans_eq (by ring))

theorem cambiaK (hn : 0<n) (ha : 0 ≤ A) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    (hx : Entradas X (T/(n:ℝ))) (hy : Entradas Y (T/(n:ℝ)))
    (he : Entradas (X-Y) (D/(n:ℝ)^2)) (i j : LineasD n) :
    |segundaK hn X i j - segundaK hn Y i j| ≤ (32*D*T*A/n)/n := by
  have hp : (0:ℝ)<n := by positivity
  simp only [segundaK,ReinasC2Radios.Bandas.lee,← sum_sub_distrib]
  refine (cuadricula (n:=n) (T:=4*(4*((2*D*T)/(n:ℝ)^3*(A/n)))) _ ?_).trans_eq ?_
  · intro q
    refine ReinasFirmada.Doble.cuatro fun a => ReinasFirmada.Doble.cuatro fun b => ?_
    split
    · rw [sub_self,abs_zero]; positivity
    · rw [← sub_mul]
      exact productoAbsoluto (dosEntradas hx hy he _ _ _ _) (hw q)
  field_simp
  ring

theorem cambiaD (hn : 0<n)
    (hw : ∀ q : PuntoV n, |pesoCorte n q| ≤ B)
    (hx : Entradas X (T/(n:ℝ))) (hy : Entradas Y (T/(n:ℝ)))
    (he : Entradas (X-Y) (D/(n:ℝ)^2)) (i j : LineasD n) :
    |segundaD hn X i j - segundaD hn Y i j| ≤ (8*D*T*B/n)/n := by
  have hp : (0:ℝ)<n := by positivity
  rw [segundaD,segundaD,← sub_div,abs_div,abs_of_pos hp,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (cuadricula (n:=n) (T:=4*((2*D*T)/(n:ℝ)^3)*B) _ ?_).trans_eq ?_
  · intro q
    rw [← sub_mul,← sum_sub_distrib]
    exact productoAbsoluto (ReinasFirmada.Doble.cuatro fun k =>
      dosEntradas hx hy he _ _ _ _) (hw q)
  field_simp
  ring

theorem cambiaMisma (hn : 0<n) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    (he : Entradas (X-Y) (D/(n:ℝ)^2)) (i j : LineasD n) :
    |misma hn X i j - misma hn Y i j| ≤ (16*D*A/n)/n := by
  have h : misma hn X i j - misma hn Y i j = misma hn (X-Y) i j := by
    simp only [ReinasC2Radios.Bandas.misma,ReinasC2Radios.Bandas.lee,← sum_sub_distrib,Matrix.sub_apply]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  rw [h]
  have ht : Entradas (X-Y) ((D/n)/n) := by rw [show D/(n:ℝ)/n = D/(n:ℝ)^2 by ring]; exact he
  exact (mismaCota hn ha (by positivity : 0 ≤ D/(n:ℝ)) hw ht i j).trans_eq (by ring)

theorem cambiaExterior (hn : 0<n) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    {F G : LineasD n → LineasD n → ℝ} (hf : ∀ i j, |F i j - G i j| ≤ (B/n)/n)
    (q : PuntoV n) :
    |celda hn F q - celda hn G q| ≤ (16*B*A)/n := by
  have h : celda hn F q - celda hn G q = celda hn (fun i j => F i j - G i j) q := by
    simp only [ReinasC2Radios.Bandas.celda,← mul_sub,← sum_sub_distrib]
    apply congrArg ((n:ℝ)^2 * ·)
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  rw [h]
  exact (celdaCota hn ha (by positivity : 0 ≤ B/(n:ℝ)) hw
    (F:=fun i j => F i j - G i j) hf q).trans_eq (by ring)

def trazas (hn : 0<n) (X : MatV n) (q : PuntoV n) :=
  (2*celda hn (misma hn X) q + celda hn (segundaK hn X) q +
    2*celda hn (segundaD hn X) q)/4

def coste (A B D T : ℝ) :=
  (2*(16*(16*D*A)*A) + 16*(32*D*T*A)*A + 2*(16*(8*D*T*B)*A))/4

theorem cambiaTres (hn : 0<n) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hw : ∀ q : PuntoV n, |masaK q| ≤ A/n)
    (hv : ∀ q : PuntoV n, |pesoCorte n q| ≤ B)
    (hx : Entradas X (T/(n:ℝ))) (hy : Entradas Y (T/(n:ℝ)))
    (he : Entradas (X-Y) (D/(n:ℝ)^2)) (q : PuntoV n) :
    |trazas hn X q - trazas hn Y q| ≤ coste A B D T / n := by
  have l := cambiaExterior hn ha (by positivity : 0 ≤ 16*D*A) hw
    (cambiaMisma hn ha hd hw he) q
  have k := cambiaExterior hn ha (by positivity : 0 ≤ 32*D*T*A) hw
    (cambiaK hn ha ht hd hw hx hy he) q
  have d := cambiaExterior hn ha (by positivity : 0 ≤ 8*D*T*B) hw
    (cambiaD hn hv hx hy he) q
  have h₂ : |(2:ℝ)| ≤ 2 := by norm_num
  rw [trazas,trazas,← sub_div,add_sub_add_comm,add_sub_add_comm,
    ← mul_sub,← mul_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (productoAbsoluto h₂ l) k))
    (productoAbsoluto h₂ d))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold coste
  ring

def fijas (N : NucleoL) : Valor := fun n q =>
  trazas (Nat.zero_lt_of_lt q.1.isLt) (muestraJ N.J n) q

theorem precioFijo (hN : nucleoFisicoJ P N) (hc : comparable N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : PuntoV n,
      |reunido n q - (contactoFis n q - fijas N n q)| ≤ C/n := by
  obtain ⟨A,ha,hA⟩ := acotada masaConcorde
  obtain ⟨B,hb,hB⟩ := acotada pesoCC
  obtain ⟨M,hm,hM⟩ := precioMuestra hN
  obtain ⟨T,D,ht,hd,h⟩ := hc
  refine ⟨coste A B D (T+M),by unfold coste; positivity,?_⟩
  filter_upwards [hA,hB,hM,h,eventually_gt_atTop 0] with n a b m e hn q
  have hp : (0:ℝ)<n := by positivity
  have hw (r : PuntoV n) : |masaK r| ≤ A/n := by
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul]
    exact a r
  have hx : Entradas (restoGram n) ((T+M)/n) := fun i j =>
    (e.1 i j).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hm) hp.le)
  have hy : Entradas (muestraJ N.J n) ((T+M)/n) := fun i j =>
    (m i j).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left ht) hp.le)
  change |contactoFis n q - trazas hn (restoGram n) q -
    (contactoFis n q - trazas hn (muestraJ N.J n) q)| ≤ _
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact cambiaTres hn ha hb (add_nonneg ht hm) hd hw b hx hy e.2 q

def defecto (n : ℕ) :=
  if hn : 0<n then (n:ℝ)*discrepancia hn (integranda hn) else 0

theorem mediaContacto (hn : 0<n) :
    promedioPlano (contactoFis n) = defecto n := by
  rw [defecto,dif_pos hn,← contactoExacto hn,ReinasFibras.Malla.contacto,dif_pos hn]
  simp only [promedioPlano,contactoFis,← mul_sum]
  ring

/-- Una sola elección sirve para todos los tamaños. No se identifica por
elección el perfil de la inversa con el de la variación. -/
theorem fisicaFija :
    ∃ (P : Perfil) (N : NucleoL) (C : ℝ), nucleoFisicoJ P N ∧ Plano P ∧
      comparable N ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        |ReinasC2Campo.Malla.residual n -
          (defecto n - promedioPlano (fijas N n))| ≤ C/n := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  obtain ⟨C,hC,e⟩ := precioFijo hN hc
  refine ⟨P,N,C,hN,hP,hc,hC,?_⟩
  filter_upwards [e,casi,eventually_gt_atTop 0] with n he heq hn
  have h := cotaPromedioPlano hn (g:=reunido n)
    (f:=fun q => contactoFis n q - fijas N n q) he
  rw [heq,← mediaContacto hn]
  simpa only [promedioPlano,sum_sub_distrib,sub_div] using h

/-- La cancelación se pide una sola vez, en el promedio. La pérdida por
cambiar simultáneamente las tres lecturas se absorbe en la tolerancia. -/
def Aproxima (N : NucleoL) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : Valor, Control u ∧ ∀ᶠ n : ℕ in atTop,
    |defecto n - promedioPlano (fijas N n) - promedioPlano (u n)| ≤ ε

theorem firmada (hN : nucleoFisicoJ P N) (hc : comparable N) (hu : Aproxima N) :
    MediaFirmada := by
  obtain ⟨C,_,e⟩ := precioFijo hN hc
  intro ε hε
  obtain ⟨u,hc',h⟩ := hu (ε/2) (by linarith)
  have ht : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨u,hc',?_⟩
  filter_upwards [e,h,eventually_gt_atTop 0,ht.eventually (gt_mem_nhds
    (show (0:ℝ)<ε/2 by linarith))] with n he hu' hn hsmall
  have ha : |promedioPlano (reunido n) - (defecto n - promedioPlano (fijas N n))| ≤ C/n := by
    rw [← mediaContacto hn]
    simpa only [promedioPlano,sum_sub_distrib,sub_div] using
      cotaPromedioPlano hn (g:=reunido n) (f:=fun q => contactoFis n q - fijas N n q) he
  have hb := (abs_sub_le _ _ _).trans (add_le_add ha hu')
  have hh : C/(n:ℝ) < ε/2 := hsmall
  have hv : |promedioPlano (reunido n) - promedioPlano (u n)| ≤ ε := hb.trans (by linarith)
  simpa only [promedioPlano,sum_sub_distrib,sub_div] using hv

/-! Una línea fijada. El caso separable admite todas las coincidencias y
conserva los dos pares ordenados de caras distintas. -/
open ReinasC2Campo.Malla (haz hazConcorde foto)
open ReinasC2Avance.Traza (aproxima)
open ReinasFirmada.Doble (ambas)
open ReinasFirmada (cargaOtra)

theorem perfilMasa : ReinasC2Campo.Malla.Aproxima amplitud := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  have w : ReinasC2Campo.Malla.Aproxima pCel := by
    have hp : ReinasFirmada.Doble.comun (pesoV P) := pesoLipschitz hN.choose
    obtain ⟨A,ha,ht⟩ := hP
    refine ⟨_,hp,ReinasC2Avance.Traza.aproxima hp ha ?_⟩
    filter_upwards [ht,eventually_ge_atTop 1] with n hn h₁ p
    have he : (1:ℝ) ≤ n := by exact_mod_cast h₁
    rw [pCel,tablaCeldaV]
    exact (hn _ _).trans (div_le_div_of_nonneg_left ha (by positivity)
      (le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)))
  have t (i : Fin 4) : ReinasC2Campo.Malla.Aproxima (presionCara i) := by
    obtain ⟨B,hb,_,_,h⟩ := ReinasFirmada.controlesCarga hN
    let k := ReinasFirmada.Doble.fija i
    have hl : ReinasFirmada.Doble.comun (fun _ p => ReinasFirmada.Doble.carga P N (centroHoja p k)) := by
      refine ⟨B,hb,?_⟩
      intro n m x y
      exact (h k _ _ (domPuntoHoja k (geoMedio x.1) (geoMedio x.2))
        (domPuntoHoja k (geoMedio y.1) (geoMedio y.2))).trans
        (mul_le_mul_of_nonneg_left (distanciaPuntoHoja k _ _ _ _) hb)
    have hh := (ReinasFirmada.Doble.comun.fijaC 3).prod hl
    obtain ⟨K,hk,hK⟩ := aproximaPresion hN hP hc
    refine ⟨_,hh,ReinasC2Avance.Traza.aproxima hh hk ?_⟩
    filter_upwards [hK,eventually_gt_atTop 0] with n hn h₀ p
    have he := hn h₀ (caraFisicaV h₀ p i)
    rw [fotoCeldaV,ambas p i] at he
    split at he
    · exact he
    rw [show ReinasFirmada.Doble.carga P N (ReinasFirmada.otraCopia
      (centroHoja p (ReinasFirmada.Doble.fija i))) =
      ReinasFirmada.Doble.carga P N (centroHoja p (ReinasFirmada.Doble.fija i))
      from cargaOtra hN _] at he
    exact he
  have g := (ReinasC2Campo.Malla.constante 3).prod w
  have r := g.menos (ReinasC2Campo.Malla.suma _ t)
  have he : amplitud = fun n p => pCel n p *
      ((3*pCel n p - ∑ i, presionCara i n p) + 3*pCel n p) := by
    funext n p
    have hn := Nat.zero_lt_of_lt p.1.isLt
    unfold amplitud masaK pesoUnoV
    rw [ReinasTriple.Malla.comun,ReinasC2Paso.Exterior.jota,sumaCarasV hn,← mul_assoc]
    rfl
  rw [he]
  exact w.prod (r.mas g)

abbrev CampoLinea := ∀ n, LineasD n → ℝ

def enCara (f : CampoLinea) (i : Fin 4) : Valor := fun n p =>
  f n (caraFisicaV (Nat.zero_lt_of_lt p.1.isLt) p i)

def pesoInterior (g : CampoLinea) (i : Fin 4) : Valor := fun n p =>
  ∑ k, if k = i then 0 else enCara g k n p * amplitud n p

def rango (f g : CampoLinea) (n : ℕ) : MatV n :=
  Matrix.of fun i j => f n i * g n j / (n:ℝ)

theorem indice (hn : 0<n) {p q : PuntoV n} {i j : Fin 4}
    (h : caraFisicaV hn p i = caraFisicaV hn q j) : i = j := by
  have e := congrArg (fun a => lineaFis (lineasHojas hn a)) h
  simp only [fotoCeldaV] at e
  exact (geoCara p.1 p.2 i).2.1.symm.trans
    ((congrArg (fun l => geoId l.1) e).trans (geoCara q.1 q.2 j).2.1)

theorem porLinea (hn : 0<n) (f g : CampoLinea) (p : PuntoV n) (i j : Fin 4) :
    (n:ℝ)*ReinasC2Radios.Bandas.misma hn (rango f g n)
      (caraFisicaV hn p i) (caraFisicaV hn p j) =
      enCara f j n p * haz (pesoInterior g i) i n p := by
  have hp : (0:ℝ)<n := by positivity
  simp only [ReinasC2Radios.Bandas.misma,ReinasC2Radios.Bandas.lee,haz,
    ReinasC2Campo.Malla.lee,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have h : caraFisicaV hn q b = caraFisicaV hn p i ↔ foto hn q b = foto hn p i :=
    (lineasHojas hn).symm.injective.eq_iff
  by_cases e : caraFisicaV hn q b = caraFisicaV hn p i
  · have he := h.mp e
    have r := indice hn e
    subst b
    rw [if_pos he,pesoInterior,Finset.sum_div,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst k
      simp
    · have hki : caraFisicaV hn q k ≠ caraFisicaV hn q i := fun u => hk (indice hn u)
      simp only [if_neg hki,if_neg hk,if_pos e,enCara,rango,Matrix.of_apply,amplitud]
      field_simp
      ring
  · have he := mt h.mpr e
    simp [e,he]

def tramo (f g : CampoLinea) : Valor := fun n p =>
  ∑ i, ∑ j, if i = j then 0 else
    (enCara f j n p * haz (pesoInterior g i) i n p) * amplitud n p

theorem identifica (hn : 0<n) (f g : CampoLinea) (p : PuntoV n) :
    ReinasC2Radios.Bandas.celda hn (ReinasC2Radios.Bandas.misma hn (rango f g n)) p =
      tramo f g n p := by
  simp only [ReinasC2Radios.Bandas.celda,tramo,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp
  · have he : caraFisicaV hn p i ≠ caraFisicaV hn p j := fun h => e (indice hn h)
    rw [if_neg he,if_neg e,← porLinea hn,amplitud]
    ring

theorem tramoConcorde {f g : CampoLinea} (hf : ∀ i, Concorde (enCara f i))
    (hg : ∀ i, ReinasC2Campo.Malla.Aproxima (enCara g i)) : Concorde (tramo f g) := by
  have h (i : Fin 4) : Concorde (haz (pesoInterior g i) i) := by
    apply hazConcorde
    apply ReinasC2Campo.Malla.suma (fun k n p =>
      if k=i then 0 else enCara g k n p * amplitud n p)
    intro k
    by_cases e : k = i
    · simp only [if_pos e]
      exact ReinasC2Campo.Malla.constante 0
    simp only [if_neg e]
    exact (hg k).prod perfilMasa
  have r (i j : Fin 4) : Concorde (fun n p => if i = j then 0 else
      (enCara f j n p * haz (pesoInterior g i) i n p) * amplitud n p) := by
    by_cases e : i = j
    · simp only [if_pos e]
      exact cte Prueba 0
    simp only [if_neg e]
    have a := hf j
    have b := h i
    have c := masaConcorde
    unfold Concorde at *
    exact (a.por b).por c
  exact sumaFija univ (fun i n p => ∑ j, if i = j then 0 else
    (enCara f j n p * haz (pesoInterior g i) i n p) * amplitud n p)
    (fun i => sumaFija univ (fun j n p => if i = j then 0 else
      (enCara f j n p * haz (pesoInterior g i) i n p) * amplitud n p) (r i))

def trazaK2 (X : ∀ n, MatV n) (n : ℕ) :=
  (X n * ReinasC2Paso.Exterior.pares n * ReinasC2Paso.Exterior.pares n).trace

theorem limiteRango {f g : CampoLinea} (hf : ∀ i, Concorde (enCara f i))
    (hg : ∀ i, ReinasC2Campo.Malla.Aproxima (enCara g i)) :
    ∃ a D : ℝ, Tendsto (trazaK2 (rango f g)) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |trazaK2 (rango f g) n - a| ≤ D/n := by
  obtain ⟨a,D,ha,hD⟩ := limiteConTasa (tramoConcorde hf hg)
  have h : trazaK2 (rango f g) =ᶠ[atTop] (fun n => promedioPlano (tramo f g n)) := by
    filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
    rw [trazaK2,ReinasC2Radios.Bandas.tres hn hd,← ReinasC2Radios.Bandas.completa]
    exact congrArg promedioPlano (funext (identifica (by omega) f g))
  refine ⟨a,D,ha.congr' h.symm,?_⟩
  filter_upwards [h,hD] with n he h'
  rw [he]
  exact h'

end
end ReinasC2Comparacion.Variacion
