import ReinasFibras.Lineas
import ReinasFirmada

namespace ReinasFibras.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasRefina.Cierre
open ReinasFirmada.Doble ReinasFibras.Fibra
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2000

variable {n : ℕ} {P : Perfil} {N : NucleoL}

/-- Se descarta solamente el campo de retorno. Se mantienen juntas
las entradas de la inversa, incluso si las dos caras son la misma. -/
def conserva (P : Perfil) (N : NucleoL) (n : ℕ) :=
  ReinasFirmada.Doble.desplaza P N (ReinasDoble.Inversa.incremento P N.J n) (fun _ => 0)

theorem restoDeCarga (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => if hn : 0<n then (n:ℝ) *
      (discrepancia hn (prueba P N hn) - promedioPlano (conserva P N n)) else 0)
      atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := retornoCelda hN
  obtain ⟨D,hd,hD⟩ := precioMuestra hN
  obtain ⟨C,hc,hC⟩ := pesoAcotado hN.choose
  have h₀ := hB.const_mul (3 * costeFactor (9/2) D C)
  rw [mul_zero] at h₀
  refine squeeze_zero_norm' ?_ h₀
  filter_upwards [eventually_gt_atTop 0,hD] with n hn hx
  rw [dif_pos hn,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (n:ℝ) by positivity),
    ← (errorFirmado hN hn).2,mul_left_comm (3 * costeFactor (9/2) D C)]
  refine mul_le_mul_of_nonneg_left (cotaPromedioPlano hn ?_) (Nat.cast_nonneg _)
  intro p
  have h₃ : |(3:ℝ)| ≤ 3 := by norm_num
  have t := productoAbsoluto
    (productoAbsoluto h₃ (cotaFactor hn hd hx (hC n) (9/2) p)) ((h hn).2 p)
  simp only [ReinasFirmada.Doble.perturba,conserva,ReinasFirmada.Doble.desplaza,mul_zero,sub_zero]
  rw [show ∀ a b : ℝ, a-b-a = -b from fun a b => by ring,abs_neg]
  exact t

/-- Lectura densa de los dos índices. Sólo cuenta la parte simétrica
de los 16 contactos y los cuatro contactos propios se cobran una vez. -/
def simetrica (hn : 0<n) (Y : MatV n) (p : PuntoV n) (i j : Fin 4) : ℝ :=
  (Y (caraFisicaV hn p i) (caraFisicaV hn p j) +
    Y (caraFisicaV hn p j) (caraFisicaV hn p i))/2

theorem diagonal (hn : 0<n) (Y : MatV n) (p : PuntoV n) :
    diagonalEscaladaV Y p = (n:ℝ) * ∑ i, simetrica hn Y p i i := by
  rw [diagonalEscaladaV,diagonalLeidaV,sumaCarasV hn]
  refine congrArg ((n:ℝ) * ·) (sum_congr rfl fun i _ => ?_)
  unfold simetrica
  ring

theorem entrada (hn : 0<n) (Y : MatV n) (p : PuntoV n) :
    entradaEscaladaV Y p p = (n:ℝ) * ∑ i, ∑ j, simetrica hn Y p i j := by
  rw [entradaEscaladaV,enlaceV,sumaCarasV hn]
  apply congrArg ((n:ℝ) * ·)
  simp only [sumaCarasV hn p,simetrica,← Finset.sum_div,Finset.sum_add_distrib]
  have h : (∑ i, ∑ j, Y (caraFisicaV hn p j) (caraFisicaV hn p i)) =
      ∑ i, ∑ j, Y (caraFisicaV hn p i) (caraFisicaV hn p j) := sum_comm
  rw [h]
  ring

def lectura (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) :=
  let A := simetrica hn (ReinasDoble.Inversa.incremento P N.J n) p
  let w := pesoV P n p
  let propios := (n:ℝ) * ∑ i, A i i
  let pares := (n:ℝ) * ∑ i, ∑ j, if i = j then 0 else A i j
  (3/2)*w^2*propios + (3*w^2 - (3/2)*w*(areaV P n p + centro P N p))*pares

theorem dosLecturas (P : Perfil) (N : NucleoL) (hn : 0<n) :
    conserva P N n = lectura P N hn := by
  funext p
  let Y := ReinasDoble.Inversa.incremento P N.J n
  let A := simetrica hn Y p
  have h (i : Fin 4) : (∑ j, A i j) =
      (∑ j, if i=j then 0 else A i j) + A i i := by
    have q : (∑ j, if i=j then A i j else 0) = A i i := by simp
    conv_rhs => rhs; rw [← q]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases t : i = j <;> simp [t]
  have he : entradaEscaladaV Y p p =
      (n:ℝ) * ((∑ i, ∑ j, if i=j then 0 else A i j) + ∑ i, A i i) := by
    rw [entrada hn,← sum_add_distrib]
    exact congrArg ((n:ℝ) * ·) (sum_congr rfl fun i _ => h i)
  change ReinasFirmada.Doble.desplaza P N Y (fun _ => 0) p = _
  simp only [ReinasFirmada.Doble.desplaza,he,diagonal hn,lectura,mul_zero,sub_zero]
  dsimp only [A,Y]
  ring

def contacto (m : ℕ) :=
  if h : 0<m then (m:ℝ) * promedioPlano (lectura perfilIntegradoC nucleoIntegradoC h)
  else 0

def conjunto (m : ℕ) := contacto m + segundaBase m

theorem sustituye : Tendsto (fun n : ℕ => interiorSolo n - conjunto n) atTop (𝓝 0) := by
  apply (restoDeCarga fisicoIntegradoC).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [interiorSolo,conjunto,add_sub_add_right_eq_sub,contacto,respuestaInterior,
    dif_pos hn,dif_pos hn,dif_pos hn,dosLecturas _ _ hn,mul_sub]

theorem reduce (b : ℝ) :
    Tendsto interiorSolo atTop (𝓝 b) ↔ Tendsto conjunto atTop (𝓝 b) :=
  ReinasDoble.Reduccion.mismaMeta sustituye

end
end ReinasFibras.Malla
