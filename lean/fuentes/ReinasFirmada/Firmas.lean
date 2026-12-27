import ReinasFirmada.Cargas
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


variable {n : ℕ} {P : Perfil} {N : NucleoL}

def centroPunto (P : Perfil) (N : NucleoL) (p : PuntoV n) :=
  let X := muestraJ N.J n
  let w := pesoV P n p
  let e := entradaEscaladaV X p p
  let d := diagonalEscaladaV X p
  (3*e-3/2*d)*w^2 - 3/2*(e-d)*w*areaV P n p -
    3*factorParV (ReinasEnergia.peso P) X p (9/2)*centro P N p

/-- La primera densidad sólo requiere valores puntuales. -/
theorem localiza (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) :
    centroPunto P N p = ReinasMetas.Malla.lectura (pesoV P n p) (∑ i, ∑ j, caraJ N i j n p)
      (∑ i, caraJ N i i n p) (areaV P n p) (centro P N p) := by
  have he : entradaEscaladaV (muestraJ N.J n) p p = ∑ i, ∑ j, caraJ N i j n p := by
    rw [entradaEscaladaV,enlaceCarasV hn]
    simp only [mul_sum,leeCara]
  have hd : diagonalEscaladaV (muestraJ N.J n) p = ∑ i, caraJ N i i n p := by
    rw [diagonalEscaladaV,diagonalLeidaV,sumaCarasV hn]
    simp only [mul_sum,leeCara]
  simp only [centroPunto,ReinasMetas.Malla.lectura,factorParV,he,hd,pesoV]

def desplaza (P : Perfil) (N : NucleoL) (Y : MatV n) (r : PuntoV n → ℝ) (p : PuntoV n) :=
  let w := pesoV P n p
  let e := entradaEscaladaV Y p p
  let d := diagonalEscaladaV Y p
  (3*e-3/2*d)*w^2 - 3/2*(e-d)*w*(areaV P n p + centro P N p) -
    3*factorParV (ReinasEnergia.peso P) (muestraJ N.J n) p (9/2)*r p

def perturba (P : Perfil) (N : NucleoL) (hn : 0<n) :=
  desplaza P N (ReinasDoble.Inversa.incremento P N.J n) (regresa P N hn)

/-- Exactamente los dos productos que se hacen pequeños antes de amplificar. -/
theorem dosProductos (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) :
    let X := muestraJ N.J n
    let Y := ReinasDoble.Inversa.incremento P N.J n
    let z := ReinasMetas.Malla.accion X (areas P) p
    let t := ReinasMetas.Malla.accion Y (areas P) p
    pieza P X p + ReinasDoble.Inversa.lineal P X Y p - (centroPunto P N p + perturba P N hn p) =
      3/2*(entradaEscaladaV Y p p - diagonalEscaladaV Y p)*pesoV P n p*(centro P N p-z) -
      3*factorParV (ReinasEnergia.peso P) X p (9/2)*(z+t-centro P N p-regresa P N hn p) := by
  simp only [ReinasMetas.Malla.pieza,ReinasDoble.Inversa.lineal,centroPunto,perturba,desplaza,pesoV,areaV]
  ring

theorem dosPotencias (hN : nucleoFisicoJ P N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 0<n) (p : PuntoV n),
      |pieza P (muestraJ N.J n) p + ReinasDoble.Inversa.lineal P (muestraJ N.J n) (ReinasDoble.Inversa.incremento P N.J n) p -
        (centroPunto P N p + perturba P N hn p)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨A,ha,hA⟩ := precioIncremento hN
  obtain ⟨D,hd,hD⟩ := precioMuestra hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  obtain ⟨C,hc,hC⟩ := sinCorregir hN
  obtain ⟨W,hw,hW⟩ := conCorreccion hN
  refine ⟨3/2*(20*A)*B*C + 3*costeFactor (9/2) D B*W, by unfold costeFactor; positivity, ?_⟩
  filter_upwards [hA,hD] with n hy hx
  intro hn p
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨hv,he⟩ := escalaEnlacesV hy p p
  have he' : |entradaEscaladaV (ReinasDoble.Inversa.incremento P N.J n) p p -
      diagonalEscaladaV (ReinasDoble.Inversa.incremento P N.J n) p| ≤ 20*A/(n:ℝ) :=
    (restaAbsoluta he hv).trans_eq (by field_simp <;> ring)
  have h₂ : |(3/2:ℝ)| ≤ 3/2 := (abs_of_pos (by norm_num : (0:ℝ)<3/2)).le
  have h₃ : |(3:ℝ)| ≤ 3 := by norm_num
  have t := hC hn p
  rw [abs_sub_comm] at t
  have r := productoAbsoluto (productoAbsoluto (productoAbsoluto h₂ he') (hB n p.1 p.2)) t
  have s := productoAbsoluto (productoAbsoluto h₃ (cotaFactor hn hd hx (hB n) (9/2) p)) (hW hn p)
  rw [dosProductos P N hn p]
  exact (restaAbsoluta r s).trans_eq (by ring)

def campo (P : Perfil) (N : NucleoL) (hn : 0<n) (z : Linea) (p : PuntoV n) :=
  ∑ i, columna N hn (lineasHojas hn (caraFisicaV hn p i)) z * carga P N z

def muestrario (N : NucleoL) (hn : 0<n) (z : Linea) : MatV n :=
  Matrix.of fun i j => (1/(n:ℝ)) * (columna N hn (lineasHojas hn i) z *
    N.J z (lineaFis (lineasHojas hn j)))

def prueba (P : Perfil) (N : NucleoL) (hn : 0<n) (z : Linea) :=
  promedioPlano (desplaza P N (muestrario N hn z) (campo P N hn z))

theorem errorPunto (hN : nucleoFisicoJ P N) (hn : 0<n) (p : PuntoV n) :
    EsError hn (perturba P N hn p)
      (fun z => desplaza P N (muestrario N hn z) (campo P N hn z) p) := by
  let S := soportePuntoV p
  have hY (i j : LineasD n) : EsError hn (ReinasDoble.Inversa.incremento P N.J n i j)
      (fun z => muestrario N hn z i j) := by
    simpa only [integrando,muestrario,Matrix.of_apply,parColumna] using errorMatriz hN hn i j
  have he : EsError hn (entradaEscaladaV (ReinasDoble.Inversa.incremento P N.J n) p p)
      (fun z => entradaEscaladaV (muestrario N hn z) p p) :=
    (errorSuma S (fun i => errorSuma S (hY i))).izq (n:ℝ)
  have hd : EsError hn (diagonalEscaladaV (ReinasDoble.Inversa.incremento P N.J n) p)
      (fun z => diagonalEscaladaV (muestrario N hn z) p) :=
    (errorSuma S (fun i => hY i i)).izq (n:ℝ)
  have hv : EsError hn (regresa P N hn p) (fun z => campo P N hn z p) :=
    errorSuma univ (fun i => vueltaEsError hN hn (lineasHojas hn (caraFisicaV hn p i)))
  let w := pesoV P n p
  have ht := ((he.menos hd).izq (3/2)).der w
  have hs := ((he.izq 3).menos (hd.izq (3/2))).der (w^2)
  exact (hs.menos (ht.der (areaV P n p + centro P N p))).menos
    (hv.izq (3*factorParV (ReinasEnergia.peso P) (muestraJ N.J n) p (9/2)))

theorem errorFirmado (hN : nucleoFisicoJ P N) (hn : 0<n) :
    EsError hn (promedioPlano (perturba P N hn)) (prueba P N hn) :=
  (errorSuma univ (errorPunto hN hn)).divide ((n:ℝ)^2)

theorem promedioFirmado (hN : nucleoFisicoJ P N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0<n,
      |(mediaBase P N.J n + promedioPlano (ReinasDoble.Inversa.lineal P (muestraJ N.J n) (ReinasDoble.Inversa.incremento P N.J n))) -
       (promedioPlano (centroPunto P N (n:=n)) + discrepancia hn (prueba P N hn))|
       ≤ K/(n:ℝ)^2 := by
  obtain ⟨K,hk,h⟩ := dosPotencias hN
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with n h
  intro hn
  have hs := cotaPromedioPlano hn (g:=fun p => pieza P (muestraJ N.J n) p +
    ReinasDoble.Inversa.lineal P (muestraJ N.J n) (ReinasDoble.Inversa.incremento P N.J n) p)
    (f:=fun p => centroPunto P N p + perturba P N hn p) (h hn)
  rw [← (errorFirmado hN hn).2]
  simpa only [mediaBase,mediaExterior,promedioPlano,sum_add_distrib,add_div] using hs

end
end ReinasFirmada.Doble
