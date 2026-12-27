import ReinasC2Filas

/-! Segunda traza de Jacobi del apéndice C. Las dos respuestas y las
diagonales de calibre se toman sobre el tablero físico, antes del límite. -/
namespace ReinasC2Cierre.Trazas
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
open ReinasC2Filas.Perfil
open ReinasC2Conjunto.Malla (Tasa)
open scoped Classical Matrix
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600
variable {n : ℕ}

/-- Cambio de normalización de la segunda traza. La parte de rango uno
se incluye en la traza de kDos antes de usar la identidad física. -/
theorem jacobi (hn : 128 ≤ n) (hd : 0 < detFis n) :
    trazaDos n = trazaV (restoGram n) (vM n) (wM n) := by
  have h : (normalDos n).trace = (kDos n).trace + pares n (restoGram n) (kDos n) :=
    descomponeTraza n (kDos n)
  rw [trazaDos,h,(trazasSimples hn hd).2]
  exact trazaEnV hn hd

/-- Por las ecuaciones de margen la diagonal residual se anula exactamente. -/
theorem sinDefecto (hn : 128 ≤ n) (hd : 0 < detFis n) : defectoV (vM n) = 0 := by
  have h (i : LineasD n) : cruceUno n (vM n) i i = baseV n i := by
    rw [(diagonalesCruce hn hd i).2.1,baseSinRespuestaV,Matrix.diagonal_apply_eq]
  simp only [defectoV,h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero]

/-- Pesos de cruce de los dos órdenes de Taylor con la normalización
de derivada segunda de la malla. -/
theorem pesosFisicos (hn : 128 ≤ n) :
    vM n + aporte1 n = pesoUnoV (restoGram n) ∧
    wM n + aporte2 (n:=n) (vM n) = pesoDosV (restoGram n) := by
  constructor
  · funext a
    rw [Pi.add_apply,respuestaUno,(fuenteJota a).2,pesoUnoV,mul_add]
  · funext a
    rw [Pi.add_apply,respuestaDos hn,abreAporteV,respuestaUno,pesoDosV]
    ring

/-- El cuadrado de casilla tiene multiplicidad doce en la traza y
tres después de dividir por cuatro. -/
theorem cuadradoFisico (hn : 0 < n) :
    promedioPlano (ReinasC2Filas.Perfil.cuadrado n) =
      3 * ∑ a ∈ interiorT n, (pesoUnoV (restoGram n) a)^2 := by
  rw [sumaCeldasV,promedioPlano,sum_div,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [ReinasC2Filas.Perfil.cuadrado,pesoUnoV,ReinasC2Paso.Exterior.jota,
    primeraCelda,pCel]
  have hp : (0:ℝ) < n := by positivity
  field_simp
  ring

/-- La parte local absorbe el cuadrado de la traza exactamente una vez. -/
theorem filaFisica (hn : 128 ≤ n) (hd : 0 < detFis n) :
    estaticaDos n = cuboSegundoV (restoGram n) := by
  have h : estaticaDos n = localDos n + trazaDos n := (filasNormales hd).2
  obtain ⟨hx,hy⟩ := pesosFisicos hn
  rw [h,formulaSegunda hn,cuadradoFisico (by omega),jacobi hn hd,
    abreSegundaTrazaV,sinDefecto hn hd]
  rw [show cuboSegundoV (restoGram n) = localFisico n + corrienteV (restoGram n) from rfl]
  simp only [segundoAbiertoV,hx,hy,corrienteV]
  ring

/-- Constante de la segunda fila en la normalización del artículo.
Los tres sumandos retirados son la parte lisa, los cruces y la línea común. -/
noncomputable def valorDos : ℝ :=
  ReinasC2Conjunto.Malla.correccion - ReinasC2Conjunto.Malla.limiteLisa.choose / 4 -
    ReinasC2Respuesta.Cruces.limiteCruces.choose / 4 -
    ReinasC2Catalogo.Linea.limiteXKK.choose / 2

/-- El defecto de la suma conjunta se cancela en el mismo tablero.
Se conserva la tasa ya certificada de los tres productos de trazas. -/
theorem tasaDos : Tasa estaticaDos valorDos := by
  obtain ⟨C,h⟩ := ReinasC2Catalogo.Linea.tasaSaldo.resta ReinasC2Conjunto.Malla.tasaBase
  refine ⟨C,?_⟩
  filter_upwards [h,eventually_ge_atTop 128,detFisPos] with n hC hn hd
  have hp : 0 < n := by omega
  rw [ReinasC2Conjunto.Malla.conjuntoExacto hp,add_sub_cancel_left,sub_sub_cancel,sub_zero] at hC
  rw [filaFisica hn hd]
  exact hC

theorem limiteFilaDos : Tendsto estaticaDos atTop (𝓝 valorDos) := by
  obtain ⟨C,h⟩ := tasaDos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using h) ht

/-- Convergencia incondicional de la segunda traza de C1. -/
theorem limiteDos : ∃ t : ℝ, Tendsto trazaDos atTop (𝓝 t) := by
  obtain ⟨b,hb⟩ := accionSegunda
  refine ⟨valorDos-b,(limiteFilaDos.sub hb).congr' ?_⟩
  filter_upwards [detFisPos] with n hd
  have h : estaticaDos n = localDos n + trazaDos n := (filasNormales hd).2
  rw [h,add_sub_cancel_left]

end ReinasC2Cierre.Trazas
