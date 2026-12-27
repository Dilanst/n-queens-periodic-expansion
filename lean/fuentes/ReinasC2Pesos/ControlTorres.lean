import ReinasC2Pesos.Torres

/-! Control de la realización física del motor. El primer coeficiente
cuadrático está fijado por la traza de la matriz de Gram centrada. -/
namespace ReinasC2Pesos.ControlTorres
open Finset ReinasCorrespondencia ReinasComponentes ReinasComponentes.Llegada
open ReinasUnica ReinasUnica.Bloques ReinasC2Restos.Recorte
open ReinasFibras.Hoja (lineal gradoReal segundo)
open ReinasDiscos.Ancla (trazaModos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {s N G : ℕ} {K r : ℝ} {M : Motor s K} {D : Fin s → Fin s → ℝ}

/-- En grado factorial cero, el fondo es el de las sumas de cruces
ocupados. El radio se conserva incluso en los grados impares. -/
theorem coefFondo (D : Fin s → Fin s → ℝ) (r : ℝ) (k : ℕ) :
    fondoW (brutaHoja D r) k 0 = ReinasFirmada.Fases.coeficiente D (2*r) k := by
  rw [fondoW,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [brutoInicial,one_mul,brutaHoja,if_pos rfl,nivel,Finset.smul_sum,
      ReinasFirmada.Fases.coeficiente,←sum_filter]
    refine sum_congr rfl fun U hu => ?_
    rw [(mem_filter.mp hu).2,Complex.real_smul,Complex.ofReal_pow]
  intro i _ hi
  simp [brutaHoja,hi]

/-- Toda realización compatible tiene que reproducir la traza.
La potencia dos sale de la normalización del radio. La derivada
cancela el divisor dos de la suma sin orden. -/
theorem control (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hN : 1 < N) (h : Primitivas M D r N G) :
    lee (dz (serieU M (N+3*G))) 1 0 =
      (((2*r)^2 * ∑ j, ∑ i, (centrada D (i,j))^2 : ℝ) : ℂ) := by
  have hz : fondoW (brutaHoja D r) 0 0 = 1 := by
    simp [fondoW,brutoInicial,ReinasC2Restos.Recorte.constante]
  have hu := ((dosPrimitivas (N:=N) (G:=G)
    (A:=serieU M (N+3*G)) (B:=serieV M (N+3*G))
    (Z:=marcaWick (brutaHoja D r)) hz).mpr h).1 1 hN 0 (Nat.zero_le _)
  have h1 : fondoW (brutaHoja D r) 1 0 = 0 :=
    (coefFondo D r 1).trans (lineal hs hf hc (2*r))
  have h2 : fondoW (brutaHoja D r) 2 0 =
      (((2*r)^2 / 2 * ∑ j, ∑ i, (centrada D (i,j))^2 : ℝ) : ℂ) := by
    rw [coefFondo,gradoReal,segundo hs hf hc,trazaModos]
  rw [leeD]
  calc
    _ = ((1:ℂ)+1)*fondoW (brutaHoja D r) 2 0 := by
      simpa [estrella,sum_range_succ,hz,h1] using hu.symm
    _ = _ := by
      rw [h2]
      push_cast
      ring

theorem lectura (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hN : 1 < N) (h : Canon.cotejo M (Torres.base s) (Torres.lineas s)
      (Torres.filas s) (Torres.cols s) (Torres.camino D) r N G) :
    lee (dz (serieU M (N+3*G))) 1 0 =
      (((2*r)^2 * ∑ j, ∑ i, (centrada D (i,j))^2 : ℝ) : ℂ) :=
  control hs hf hc hN ((Torres.equivalencia M hs hf r N G).mp h)

end
end ReinasC2Pesos.ControlTorres
