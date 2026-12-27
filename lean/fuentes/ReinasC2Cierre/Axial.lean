import ReinasC2Cierre.Trazas

/-! Apéndice C. Contracción de la diagonal del proyector con la fuente de línea. -/
namespace ReinasC2Cierre.Axial

open Finset ReinasConjunto ReinasFila ReinasFila.Fisico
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
open ReinasCoste (Fam dobleCerrado doble_valido doble_conexo doble_coste doble_valor cubica_RCD)
open scoped Classical Matrix

set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n : ℕ}

/-- En el soporte de una casilla, las únicas entradas no nulas del
vector polar son la de fila y la de columna. -/
theorem porCasilla (p : Fin n × Fin n) :
    (∑ i ∈ inc n (raiz n) (atomoCeldaV p), matrizPi n (raiz n) i i) = 1 / (n:ℝ) := by
  let g : ℕ → ℝ := fun k => if k < n then 1 else if k < 2*n then -1 else 0
  have h : (∑ i ∈ inc n (raiz n) (atomoCeldaV p),
      polar n (raiz n) i * polar n (raiz n) i) = 2 := by
    calc
      _ = ∑ k ∈ (inc n (raiz n) (atomoCeldaV p)).image (enumera (raiz n)), g k * g k :=
        (sum_image (f := fun k => g k * g k) (enum_iny (raiz n)).injOn).symm
      _ = 2 := by
        rw [(ReinasTrayecto.soporte n (raiz n) _).1,soporteCeldaV,cuatro,
          sum_insert (by simp only [mem_insert,mem_singleton]; omega),
          sum_insert (by simp only [mem_insert,mem_singleton]; omega),
          sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
        simp only [g,if_pos p.1.isLt,if_neg (show ¬ n + p.2.val < n by omega),
          if_pos (show n + p.2.val < 2*n by omega),
          if_neg (show ¬ 2*n + (idD p.1 p.2).val < n by omega),
          if_neg (show ¬ 2*n + (idD p.1 p.2).val < 2*n by omega),
          if_neg (show ¬ 4*n + (idA p.1 p.2).val < n by omega),
          if_neg (show ¬ 4*n + (idA p.1 p.2).val < 2*n by omega)]
        norm_num
  simp only [matrizPi,Matrix.of_apply,polarRaiz,← sum_div,h]
  simpa only [mul_one] using mul_div_mul_left (1:ℝ) (n:ℝ) (by norm_num : (2:ℝ) ≠ 0)

/-- La fuente es cero en las vacantes. Cada casilla deja tres veces
el cuadrado de su masa física en la traza axial. -/
theorem cuadrados (hn : 0 < n) :
    (∑ i, matrizPi n (raiz n) i i * baseV n i) =
      3 * ∑ p : Fin n × Fin n, (tablaRaiz n p.1 p.2 / n)^2 := by
  simp only [baseV]
  rw [incidenciaV (fun i => matrizPi n (raiz n) i i) (aporte1 n)]
  calc
    _ = ∑ a ∈ interiorT n, (∑ i ∈ inc n (raiz n) a, matrizPi n (raiz n) i i) *
        aporte1 n a := by
      rw [interiorT,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [(fuenteJota a).2,campoJota]
      split <;> ring
    _ = _ := by
      rw [sumaCeldasV,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have hn' : (n:ℝ) ≠ 0 := by positivity
      have ha : aporte1 n (atomoCeldaV p) = 3 * (tablaRaiz n p.1 p.2)^2 / n :=
        (eq_div_iff hn').mpr (by rw [mul_comm]; exact aporteCeldaV p)
      rw [porCasilla,ha]
      ring

/-- El doble cerrado RCD tiene coste cero y factor −1/2. La contracción
axial es por tanto −6 veces su valor sobre la tabla raíz. -/
theorem plano :
    ∃ t : ℝ, ReinasExistencia.Plano (fun n => ∑ i, matrizPi n (raiz n) i i * baseV n i) t := by
  obtain ⟨c,K,f,hT,hf⟩ := ReinasPuente.tablasRaiz
  obtain ⟨t,ht⟩ := ReinasCoste.l4DiagramaDesde c K f ReinasConjunto.tablaRaiz hT hf
    (dobleCerrado _) (doble_valido _ cubica_RCD) (doble_conexo _ cubica_RCD)
  refine ⟨-6*t,ReinasCoste.fc_plano_congr ?_
    (ReinasCoste.fc_plano_mul (ReinasCoste.fc_plano_const (-6)) ht)⟩
  intro n hn
  rw [cuadrados hn,doble_coste _ cubica_RCD,doble_valor _ _ cubica_RCD,
    show ({.R,.C,.D} : Finset Fam).card = 3 by decide]
  change -6 * ((n:ℝ)^0 * ((-1:ℝ)^3 / 2 *
    ∑ p : Fin n × Fin n, (tablaRaiz n p.1 p.2 / n)^2)) = _
  ring

end ReinasC2Cierre.Axial
